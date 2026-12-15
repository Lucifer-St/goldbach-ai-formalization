import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two-point complete local sums and translates of the quadratic character.
Motivated by J. D. Lichtman, TwinGoldFqt, §5, p. 6. No geometric input used.
Only the complete local kernel is evaluated, not the short-sum comparison. -/
namespace FqtKernel
open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem off_diagonal (hF : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F ((x-a)*(x-b)) = -1 := by
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at hj
  let e : F ≃ F :=
    { toFun := fun t => a + (b-a)*t
      invFun := fun x => (x-a)/(b-a)
      left_inv := by
        intro t
        have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp
        ring
      right_inv := by
        intro x
        have hn : b-a ≠ 0 := sub_ne_zero.mpr hab.symm
        field_simp
        ring }
  have haux (t : F) :
      quadraticChar F ((e t-a)*(e t-b)) =
      quadraticChar F (-1) * (quadraticChar F t * quadraticChar F (1-t)) := by
    have hp : (e t-a)*(e t-b) = (b-a)^2 * ((-1) * (t * (1-t))) := by
      change (a+(b-a)*t-a)*(a+(b-a)*t-b) = _
      ring
    rw [hp, map_mul, quadraticChar_sq_one' (sub_ne_zero.mpr hab.symm), one_mul,
      map_mul, map_mul]
  rw [← Equiv.sum_comp e (fun x : F => quadraticChar F ((x-a)*(x-b)))]
  simp_rw [haux]
  rw [← Finset.mul_sum]
  change quadraticChar F (-1) * jacobiSum (quadraticChar F) (quadraticChar F) = _
  rw [hj, mul_neg, ← sq, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

theorem translate_kernel (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) =
    (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl]
    have haux (x : F) :
        quadraticChar F (x-a) * quadraticChar F (x-a) =
        1 - (if a = x then (1:ℤ) else 0) := by
      by_cases h : a = x
      · subst x; simp
      · rw [ite_eq_right h, sub_zero, ← sq, quadraticChar_sq_one (sub_ne_zero.mpr (Ne.symm h))]
    simp_rw [haux]
    simp [sum_sub_distrib]
  · rw [ite_eq_right hab, zero_sub]
    simpa only [map_mul] using off_diagonal hF hab

theorem delete_one (hF : ringChar F ≠ 2) (a b : F) :
    ∑ x ∈ (univ : Finset F).erase b, quadraticChar F (x-a) =
    -quadraticChar F (b-a) := by
  have hs : ∑ x : F, quadraticChar F (x-a) = 0 := by
    simpa only [Equiv.subRight_apply] using
      (Equiv.sum_comp (Equiv.subRight a) (quadraticChar F)).trans (quadraticChar_sum_zero hF)
  have hh := sum_erase_add (univ : Finset F) (fun x => quadraticChar F (x-a)) (mem_univ b)
  exact eq_neg_of_add_eq_zero_left (hh.trans hs)

#print axioms off_diagonal
#print axioms translate_kernel
#print axioms delete_one
end FqtKernel
