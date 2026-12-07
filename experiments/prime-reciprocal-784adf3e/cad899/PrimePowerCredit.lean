import Mathlib

namespace MertensGrid
open Finset ArithmeticFunction
noncomputable def harmonicWeight (n : ℕ) : ℝ := vonMangoldt n / ((n:ℝ) * Real.log n)

private theorem power_weight {p k : ℕ} (hp : p.Prime) (hk : 0<k) :
    harmonicWeight (p^k)=1/((k:ℝ)*(p:ℝ)^k) := by
  have lp : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold harmonicWeight
  rw [vonMangoldt_apply_pow hk.ne',vonMangoldt_apply_prime hp,Nat.cast_pow,Real.log_pow]
  field_simp

/-- Any finite set of distinct pairs (prime, exponent at least two) may be added.
The difference of strict cutoffs is managed separately at the two endpoints. -/
theorem finite_powers_credit (A B : ℕ) (P : Finset (ℕ × ℕ))
    (valid : ∀ z∈P, z.1.Prime ∧ 2≤z.2 ∧ z.1^z.2∈Ioc A B) :
    (∑ p∈(Ioc A B).filter Nat.Prime,1/(p:ℝ)) +
      (∑ z∈P,1/((z.2:ℝ)*(z.1:ℝ)^z.2)) ≤ ∑ n∈Ioc A B,harmonicWeight n := by
  classical
  let Q:=(Ioc A B).filter Nat.Prime
  let power:=fun z : ℕ × ℕ => z.1^z.2
  have inj : Set.InjOn power (P : Set (ℕ × ℕ)) := by
    intro x hx y hy eq
    obtain ⟨px,kx,_⟩:=valid x hx
    obtain ⟨py,ky,_⟩:=valid y hy
    change x.1^x.2=y.1^y.2 at eq
    have z:=congrArg Nat.minFac eq
    rw [px.pow_minFac (by omega),py.pow_minFac (by omega)] at z
    have ks : x.2=y.2 := by
      rw [←z] at eq
      by_contra h
      rcases lt_or_gt_of_ne h with h|h
      · exact (ne_of_lt (pow_lt_pow_right₀ px.one_lt h)) eq
      · exact (ne_of_gt (pow_lt_pow_right₀ px.one_lt h)) eq
    exact Prod.ext z ks
  have apart : Disjoint Q (P.image power) := by
    apply disjoint_left.mpr
    intro n prime member
    obtain ⟨z,hz,rfl⟩:=mem_image.mp member
    exact (Nat.Prime.not_prime_pow (valid z hz).2.1) (mem_filter.mp prime).2
  have sub : Q ∪ P.image power ⊆ Ioc A B := by
    intro j hj
    rcases mem_union.mp hj with qa|pa
    · exact (mem_filter.mp qa).1
    · obtain ⟨z,hz,rfl⟩:=mem_image.mp pa
      exact (valid z hz).2.2
  have wQ : (∑ p∈Q,1/(p:ℝ)) = ∑ p∈Q,harmonicWeight p := by
    apply sum_congr rfl
    intro p hp
    have prime := (mem_filter.mp hp).2
    simpa using (power_weight prime (show 0<1 by decide)).symm
  have wP : (∑ z∈P,1/((z.2:ℝ)*(z.1:ℝ)^z.2))=∑ n∈P.image power,harmonicWeight n := by
    rw [sum_image inj]
    exact sum_congr rfl (fun z hz => (power_weight (valid z hz).1 (by have:= (valid z hz).2.1;omega)).symm)
  change (∑ p∈Q,1/(p:ℝ))+_ ≤ _
  rw [wQ,wP,←sum_union apart]
  apply sum_le_sum_of_subset_of_nonneg sub
  intro n hn _
  exact div_nonneg vonMangoldt_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))

#print axioms finite_powers_credit
end MertensGrid

