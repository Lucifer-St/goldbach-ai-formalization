import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Complete finite-field autocorrelations. K is the ordinary, unscaled
Kloosterman sum, H is the square-root fibre, in the v parameter.
We parametrize K by u = inverse of the original summation variable.
No estimates, conjectures, or external transfer principles are used. -/
namespace FqtCov
open Finset
noncomputable section
variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F]
  [CommRing R] [IsDomain R] (ψ : AddChar F R)

def K (b : F) : R := ∑ u ∈ (univ : Finset F).erase 0, ψ (u⁻¹ + b*u)
def H (b : F) : R := ∑ y : F, if y^2 = b then ψ y else 0

theorem ortho (hψ : ψ ≠ 1) (u : F) :
    (∑ x : F, ψ (x*u)) = if u = 0 then (Fintype.card F : R) else 0 := by
  by_cases hu : u = 0
  · simp [hu]
  · rw [ite_eq_right hu]
    let e : F ≃ F :=
      { toFun := fun x => x*u
        invFun := fun y => y/u
        left_inv := fun x => mul_div_cancel_right₀ x hu
        right_inv := fun x => div_mul_cancel₀ x hu }
    exact (Equiv.sum_comp e ψ).trans (AddChar.sum_eq_zero_of_ne_one hψ)

theorem ortho_star (hψ : ψ ≠ 1) (u : F) :
    (∑ x ∈ (univ : Finset F).erase 0, ψ (x*u)) =
    (if u = 0 then (Fintype.card F : R) else 0) - 1 := by
  rw [eq_sub_iff_add_eq]
  have h := sum_erase_add (univ : Finset F) (fun x => ψ (x*u)) (mem_univ 0)
  simpa only [zero_mul, AddChar.map_zero_eq_one] using h.trans (ortho ψ hψ u)

omit [IsDomain R] in
theorem H_collapse (f : F → R) (h : F) :
    ∑ b : F, f b * H ψ (b+h) = ∑ z : F, f (z^2-h) * ψ z := by
  simp only [H, Finset.mul_sum, mul_ite, mul_zero, ← sub_eq_iff_eq_add]
  rw [sum_comm]
  simp

theorem HH (hψ : ψ ≠ 1) (h₂ : (2:F) ≠ 0) (h : F) :
    ∑ b : F, H ψ b * H ψ (b+h) =
    (if h = 0 then (Fintype.card F : R) else 0) - 1 := by
  rw [H_collapse]
  have row (z : F) :
      H ψ (z^2-h) * ψ z =
        ∑ u : F, if 2*u*z = u^2+h then ψ u else 0 := by
    rw [H, Finset.sum_mul, ← Equiv.sum_comp (Equiv.subRight z)
      (fun y : F => (if y^2 = z^2-h then ψ y else 0) * ψ z)]
    refine sum_congr rfl fun u _ => ?_
    change (if (u-z)^2 = z^2-h then ψ (u-z) else 0) * ψ z = _
    have e : (u-z)^2 = z^2-h ↔ 2*u*z = u^2+h := by
      constructor <;> intro h1 <;> linear_combination -h1
    simp only [e, ite_mul, zero_mul, ← AddChar.map_add_eq_mul, sub_add_cancel]
  simp_rw [row]
  rw [sum_comm, ← sum_erase_add _ _ (mem_univ (0:F))]
  have hn (u : F) (hu : u ∈ (univ : Finset F).erase 0) :
      (∑ z : F, if 2*u*z = u^2+h then ψ u else 0) = ψ u := by
    have hne : 2*u ≠ 0 := mul_ne_zero h₂ (mem_erase.mp hu).1
    have e (z : F) : 2*u*z = u^2+h ↔ z = (u^2+h)/(2*u) := by
      rw [eq_div_iff hne, mul_comm z]
    simp_rw [e]
    simp
  rw [sum_congr rfl hn]
  have he : (∑ u ∈ (univ : Finset F).erase 0, ψ u) = -1 := by
    simpa using ortho_star ψ hψ 1
  rw [he]
  by_cases h0 : h = 0
  · simp [h0, sub_eq_add_neg, add_comm]
  · simp [h0, Ne.symm h0]

theorem KH (hψ : ψ ≠ 1) [CharP F 3] (h : F) :
    ∑ b : F, K ψ b * H ψ (b+h) =
    (Fintype.card F : R) * (quadraticChar F h : R) := by
  rw [H_collapse]
  simp only [K, Finset.sum_mul, ← AddChar.map_add_eq_mul]
  rw [sum_comm]
  have row (u : F) (hu : u ∈ (univ : Finset F).erase 0) :
      (∑ z : F, ψ (u⁻¹+(z^2-h)*u+z)) = ∑ w : F, ψ (u*(w^2-h)) := by
    have hu0 := (mem_erase.mp hu).1
    have h3 : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
    rw [← Equiv.sum_comp (Equiv.addRight u⁻¹) (fun z : F => ψ (u⁻¹+(z^2-h)*u+z))]
    refine sum_congr rfl fun w _ => ?_
    change ψ (u⁻¹+((w+u⁻¹)^2-h)*u+(w+u⁻¹)) = _
    congr 1
    field_simp
    linear_combination (w*u+1)*h3
  rw [sum_congr rfl row, sum_comm]
  simp_rw [ortho_star ψ hψ, sum_sub_distrib, ← sum_filter]
  have hc := quadraticChar_card_sqrts (F:=F) (by rw [ringChar.eq F 3]; decide) h
  have he : (univ.filter (fun w : F => w^2 - h = 0)).card =
      {w : F | w^2 = h}.toFinset.card := by
    congr 1
    ext w
    simp [sub_eq_zero]
  rw [sum_const, he, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
  have hc' : ({w : F | w^2 = h}.toFinset.card : R) = (quadraticChar F h : R)+1 := by
    exact_mod_cast congrArg (fun z : ℤ => (z:R)) hc
  rw [hc']
  ring

theorem KK (hψ : ψ ≠ 1) (h : F) :
    ∑ b : F, K ψ b * K ψ (b+h) =
    (Fintype.card F : R) * ((if h = 0 then (Fintype.card F : R) else 0) - 1) := by
  let S := (univ : Finset F).erase 0
  have inner (u v : F) :
      (∑ b : F, ψ (u⁻¹+b*u) * ψ (v⁻¹+(b+h)*v)) =
      if v = -u then (Fintype.card F : R) * ψ (u*(-h)) else 0 := by
    have e (b : F) : ψ (u⁻¹+b*u) * ψ (v⁻¹+(b+h)*v) =
        ψ (u⁻¹+v⁻¹+h*v) * ψ (b*(u+v)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [e]
    rw [← Finset.mul_sum, ortho ψ hψ]
    by_cases h1 : v = -u
    · subst v
      simp [inv_neg, mul_comm h, mul_comm (Fintype.card F : R)]
    · rw [ite_eq_right h1, ite_eq_right (show u+v ≠ 0 from fun he =>
        h1 (eq_neg_of_add_eq_zero_right he)), mul_zero]
  have outer (u : F) (hu : u ∈ S) :
      (∑ b : F, ψ (u⁻¹+b*u) * K ψ (b+h)) =
      (Fintype.card F : R) * ψ (u*(-h)) := by
    simp only [K, Finset.mul_sum]
    rw [sum_comm]
    simp_rw [inner]
    have hv : -u ∈ (univ : Finset F).erase 0 :=
      mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hu).1, mem_univ _⟩
    simp [hv]
  change (∑ b : F, (∑ u ∈ S, ψ (u⁻¹+b*u)) * K ψ (b+h)) = _
  simp_rw [Finset.sum_mul]
  rw [sum_comm, sum_congr rfl outer, ← Finset.mul_sum, ortho_star ψ hψ]
  simp

theorem HK (hψ : ψ ≠ 1) [CharP F 3] (h : F) :
    (∑ b : F, H ψ b * K ψ (b+h)) =
    (Fintype.card F : R) * (quadraticChar F (-h) : R) := by
  have e := Equiv.sum_comp (Equiv.addRight h) (fun b : F => K ψ b * H ψ (b + -h))
  refine Eq.trans ?_ (e.trans (KH ψ hψ (-h)))
  refine sum_congr rfl fun b _ => ?_
  change H ψ b * K ψ (b+h) = K ψ (b+h) * H ψ (b+h + -h)
  rw [add_neg_cancel_right, mul_comm]

/-- The centered trace 6(R(v)−μ) in the ordinary character normalization. -/
def D (b : F) : R := K ψ b + (Fintype.card F : R) * H ψ b

theorem mean_zero (hψ : ψ ≠ 1) :
    (∑ b : F, D ψ b) = 0 := by
  have hH : (∑ b : F, H ψ b) = 0 := by
    simpa [AddChar.sum_eq_zero_of_ne_one hψ] using H_collapse ψ (fun _ => 1) 0
  have hK : (∑ b : F, K ψ b) = 0 := by
    unfold K
    rw [sum_comm]
    refine sum_eq_zero fun u hu => ?_
    simp_rw [AddChar.map_add_eq_mul]
    rw [← Finset.mul_sum, ortho ψ hψ, ite_eq_right (mem_erase.mp hu).1, mul_zero]
  simp only [D, sum_add_distrib, ← Finset.mul_sum, hK, hH, mul_zero, add_zero]

theorem autocorrelation (hψ : ψ ≠ 1) [CharP F 3] (h : F) :
    (∑ b : F, D ψ b * D ψ (b+h)) =
    let q := (Fintype.card F : R)
    q * ((q+1) * ((if h = 0 then q else 0) - 1) +
      q * ((quadraticChar F h : R) + (quadraticChar F (-h) : R))) := by
  have h₂ : (2:F) ≠ 0 := by
    have eq : (3:F) = 0 := by simpa using CharP.cast_eq_zero F 3
    intro he
    have : (1:F) = 0 := by linear_combination eq - he
    exact one_ne_zero this
  let q := (Fintype.card F : R)
  have prod (b : F) :
      D ψ b * D ψ (b+h) = K ψ b * K ψ (b+h) +
        q * (K ψ b * H ψ (b+h)) + q * (H ψ b * K ψ (b+h)) + q^2 * (H ψ b * H ψ (b+h)) := by
    unfold D q
    ring
  simp_rw [prod, sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    KK ψ hψ, KH ψ hψ, HK ψ hψ, HH ψ hψ h₂]
  dsimp only [q]
  ring

#print axioms HK
#print axioms mean_zero
#print axioms autocorrelation
#print axioms KK
#print axioms HH
#print axioms KH
end
end FqtCov
