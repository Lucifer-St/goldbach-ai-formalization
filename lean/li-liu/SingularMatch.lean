import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import UniformConstants

namespace SignedDensity
open GoldbachDensity LiLiuRank.SignedBinFacts Filter Finset
open scoped Topology BigOperators

noncomputable def extra (N p : Nat) : ℝ :=
  if p∈N.primeFactors.filter (2 < ·) then ((p:ℝ)-1)/((p:ℝ)-2) else 1

private theorem factor_eq {N : Nat} (ev : Even N) (pos : 0<N) (p : Nat) :
    (if p.Prime then 1+localTerm N p else 1) =
      (if p=2 then (2:ℝ) else 1)*twin p * extra N p := by
  by_cases h2 : p=2
  · subst p
    simp [twin,extra,localTerm,even_iff_two_dvd.mp ev]
    norm_num
  by_cases prime : p.Prime
  · have big : 2<p := lt_of_le_of_ne prime.two_le (Ne.symm h2)
    by_cases hd : p∣N
    · have mem := Nat.mem_primeFactors.mpr ⟨prime,hd,pos.ne'⟩
      have pr : (2:ℝ)<p := by exact_mod_cast big
      simp only [prime,ite_true,localTerm,hd,twin,big,and_self,extra,mem_filter,mem,
        h2,ite_false,one_mul]
      field_simp [show (p:ℝ)-1≠0 by linarith,show (p:ℝ)-2≠0 by linarith]
      ring
    · have out : p∉N.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
      simp [twin,extra,localTerm,prime,big,hd,out,h2]
      ring
  · have out : p∉N.primeFactors := fun h => prime (Nat.mem_primeFactors.mp h).1
    simp [prime,out,h2,extra,twin]

theorem local_product_limit {n : Nat} (hn : 0<n) (ev : Even n) :
    Tendsto (fun B => ∏ p∈primesThrough B, (1+localTerm n p)) atTop (𝓝 (sigma n)) := by
  classical
  let S := n.primeFactors.filter (2 < ·)
  have two : HasProd (fun p : Nat => if p=2 then (2:ℝ) else 1) 2 := by
    exact hasProd_ite_eq (2:Nat) (2:ℝ)
  have ext : HasProd (extra n) (∏ p∈S, (((p:ℝ)-1)/((p:ℝ)-2))) := by
    have ex : HasProd (extra n) (∏ p∈S,extra n p) := hasProd_prod_of_ne_finset_one (fun i (hi : i∉S) => by
      change (if i∈S then _ else _) = _; rw [ite_eq_right hi])
    convert ex using 1
    apply prod_congr rfl
    intro i hi
    simp only [extra,show i∈n.primeFactors.filter (2 < ·) from hi,ite_true]
  have all := (two.mul twin_product.hasProd).mul ext
  have seq := all.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  apply seq.congr'
  filter_upwards with B
  simp only [Function.comp_apply, primesThrough,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  exact (factor_eq ev hn p).symm

private theorem support_stable {B P : Nat} (PB : P≤B) (n : Nat) :
    (∑ s∈(primesThrough B).powerset, if modulusOf s≤P then localProduct n s else 0) =
       truncatedSingular n P := by
  classical
  unfold truncatedSingular
  have incl : primesThrough P ⊆ primesThrough B := by
    intro p hp
    simp only [primesThrough,mem_filter,mem_range] at *
    exact ⟨by omega,hp.2⟩
  symm
  apply sum_subset_zero_on_sdiff (Finset.powerset_mono.mpr incl) _ (fun _ _ => rfl)
  intro s hs
  obtain ⟨hB,hP⟩:=mem_sdiff.mp hs
  have sB:=mem_powerset.mp hB
  have notSmall : ¬modulusOf s≤P := by
    intro small
    apply hP
    apply mem_powerset.mpr
    intro p hp
    have prime := (mem_filter.mp (sB hp)).2
    have prodpos : 0 < modulusOf s := Finset.prod_pos (fun q hq => (mem_filter.mp (sB hq)).2.pos)
    have d : p ∣ modulusOf s := dvd_prod_of_mem id hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (Nat.le_of_dvd prodpos d).trans small;omega),prime⟩
  simp [notSmall]

/-- The full Li–Liu singular series for each even N, with a cutoff-uniform
power rate from the published Rankin bound. -/
theorem true_singular_rate {ε : ℝ} (e0 : 0<ε) :
    ∃ A : ℝ, 0<A ∧ ∀ n P : Nat, 0<n → Even n → 0<P →
      |truncatedSingular n P - sigma n| ≤ A*(n:ℝ)^ε/Real.sqrt P := by
  obtain ⟨A,hA,rankin⟩:=weighted_euler_bound e0
  refine ⟨A,hA,?_⟩
  intro n P hn he hp
  have pos : 0 < Real.sqrt (P:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
  have finite (B : Nat) (hB : P≤B) :
      |truncatedSingular n P - ∏ p∈primesThrough B, (1+localTerm n p)| ≤ A*(n:ℝ)^ε/Real.sqrt P := by
    rw [←support_stable hB n,Finset.prod_one_add]
    change |(∑ s∈(primesThrough B).powerset, if modulusOf s≤P then localProduct n s else 0) -
      (∑ s∈(primesThrough B).powerset, localProduct n s)| ≤ _
    rw [←Finset.sum_sub_distrib]
    apply (le_div_iff₀' pos).2
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) pos.le).trans
    rw [Finset.mul_sum]
    apply le_trans _ ((weighted_singular_sum n B).le.trans (rankin n B hn))
    apply sum_le_sum
    intro s _
    split_ifs with small
    · simp ; positivity
    · rw [zero_sub,abs_neg]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by exact_mod_cast (not_le.mp small).le)) (abs_nonneg _)
  exact le_of_tendsto (tendsto_const_nhds.sub (local_product_limit hn he)).abs
    ((eventually_ge_atTop P).mono (fun B hB => finite B hB))

end SignedDensity
