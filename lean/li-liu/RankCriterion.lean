import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace LiLiuRank
open scoped InnerProductSpace ComplexConjugate BigOperators
open Complex

def rankAtLeast (mu : Nat → ℝ) (k : Nat) (t : ℝ) : Prop :=
  ∃ ix : Fin k → Nat, Function.Injective ix ∧ ∀ i, t < mu (ix i)

/-- A separating family of high-mode coefficients spans at least k complex dimensions. -/
theorem rank_of_separating {mu : Nat → ℝ} {k : Nat} {t : ℝ}
    (f : Nat → (Fin k → ℂ) →ₗ[ℂ] ℂ)
    (hit : ∀ a : Fin k → ℂ, a ≠ 0 → ∃ j, t < mu j ∧ f j a ≠ 0) :
    rankAtLeast mu k t := by
  classical
  let S := {j : Nat // t < mu j}
  suffices h : Nonempty (Fin k ↪ S) by
    let e := Classical.choice h
    exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
  cases finite_or_infinite S with
  | inr h =>
    letI := h
    exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding S)⟩
  | inl h =>
    letI := Fintype.ofFinite S
    let M : (Fin k → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun j => f j.val
    have inj : Function.Injective M := by
      intro a b hab
      by_contra ne
      obtain ⟨j,hj,nz⟩ := hit (a-b) (sub_ne_zero.mpr ne)
      have eq := congrFun hab (⟨j,hj⟩ : S)
      apply nz
      rw [map_sub]
      exact sub_eq_zero.mpr eq
    have hd := M.finrank_le_finrank_of_injective inj
    have size : k ≤ Fintype.card S := by simpa using hd
    exact ⟨(Fin.castLEEmb size).trans (Fintype.equivFin S).symm.toEmbedding⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem product_re (v e : H) :
    (inner ℂ v e * inner ℂ e v).re = ‖inner ℂ e v‖^2 := by
  change RCLike.re (inner ℂ v e * inner ℂ e v) = _
  rw [inner_mul_symm_re_eq_norm, norm_mul,norm_inner_symm v e, pow_two]

theorem spectral_sum (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (mu : Nat → ℝ) (diag : ∀ j, T (e j) = (mu j : ℂ) • e j) (v : H) :
    HasSum (fun j => mu j * ‖inner ℂ (e j) v‖^2) (inner ℂ v (T v)).re := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner v (T v))
  apply h.congr_fun
  intro j
  have he := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp sym) (e j) v
  change inner ℂ (T (e j)) v = inner ℂ (e j) (T v) at he
  symm
  rw [←he,diag,inner_smul_left]
  change (inner ℂ v (e j) * (starRingEnd ℂ (mu j : ℂ) * inner ℂ (e j) v)).re = _
  rw [Complex.conj_ofReal, mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,product_re]

theorem parseval (e : HilbertBasis Nat ℂ H) (v : H) :
    HasSum (fun j => ‖inner ℂ (e j) v‖^2) (‖v‖^2) := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner v v)
  have hself : (inner ℂ v v).re=‖v‖^2 := inner_self_eq_norm_sq (𝕜:=ℂ) v
  simpa only [product_re,hself] using h

/-- The Gram matrix must dominate t times the true Hardy Gram, on every complex
coefficient vector. No loss from counting real and imaginary constraints occurs. -/
theorem rank_of_positive_trial {mu : Nat → ℝ} {k : Nat} {t : ℝ}
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (diag : ∀ j, T (e j) = (mu j : ℂ) • e j)
    (L : (Fin k → ℂ) →ₗ[ℂ] H)
    (pos : ∀ a, a ≠ 0 → t*‖L a‖^2 < (inner ℂ (L a) (T (L a))).re) :
    rankAtLeast mu k t := by
  apply rank_of_separating (fun j => (innerSL ℂ (e j)).toLinearMap.comp L)
  intro a ha
  by_contra! no
  have point (j : Nat) : mu j*‖inner ℂ (e j) (L a)‖^2 ≤ t*‖inner ℂ (e j) (L a)‖^2 := by
    by_cases hj : t < mu j
    · have zero : inner ℂ (e j) (L a) = 0 := no j hj
      simp [zero]
    · exact mul_le_mul_of_nonneg_right (le_of_not_gt hj) (sq_nonneg _)
  have l := spectral_sum T sym e mu diag (L a)
  have u := (parseval e (L a)).mul_left t
  apply (not_le_of_gt (pos a ha))
  rw [←l.tsum_eq,←u.tsum_eq]
  exact l.summable.tsum_le_tsum point u.summable

end LiLiuRank
