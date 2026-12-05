import SignedTailBridge
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace LiLiuRank.SignedTail
open Finset Complex
open scoped BigOperators InnerProductSpace

/-- Fewer than k complex modes impose fewer than 2k real equations.
The coefficients are normalized in the Euclidean coefficient norm of the statement. -/
theorem real_null_direction {k : Nat} {mu : Nat → ℝ} {t : ℝ} (low : ¬LiLiuRank.rankAtLeast mu k t)
    (f : Nat → (Fin (2*k) → ℝ) →ₗ[ℝ] ℂ) :
    ∃ a : Fin (2*k) → ℝ, (∑ i, a i^2)=1 ∧ ∀ j, t<mu j → f j a=0 := by
  classical
  let S := {j : Nat // t<mu j}
  have forbid (e : Fin k ↪ S) : False :=
    low ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩
  cases finite_or_infinite S with
  | inr inf =>
    let _ := inf
    exact (forbid (Fin.valEmbedding.trans (Infinite.natEmbedding S))).elim
  | inl fin =>
    let _ := Fintype.ofFinite S
    have card : Fintype.card S < k := by
      by_contra! h
      exact forbid ((Fin.castLEEmb h).trans (Fintype.equivFin S).symm.toEmbedding)
    let M : (Fin (2*k) → ℝ) →ₗ[ℝ] (S → ℂ) := LinearMap.pi fun j => f j.val
    have ninj : ¬Function.Injective M := by
      intro inj
      have dim := M.finrank_le_finrank_of_injective inj
      have : 2*k ≤ (Fintype.card S)*2 := by simpa [Module.finrank_pi_fintype] using dim
      omega
    have nontrivial : ∃ x, x ≠ 0 ∧ M x=0 := by
      by_contra! h
      apply ninj
      intro a b eq
      by_contra ne
      apply h (a-b) (sub_ne_zero.mpr ne)
      rw [map_sub,eq,sub_self]
    obtain ⟨x,nz,mx⟩ := nontrivial
    have coord : ∃ i, x i≠0 := by
      by_contra! none
      exact nz (funext none)
    obtain ⟨j,hj⟩ := coord
    let s := ∑ i, x i^2
    have sp : 0<s := Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨j,mem_univ _,sq_pos_of_ne_zero hj⟩
    refine ⟨(Real.sqrt s)⁻¹ • x,?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,inv_pow,Real.sq_sqrt sp.le]
      change s⁻¹*s=1
      exact inv_mul_cancel₀ sp.ne'
    · intro n hn
      have z : f n x=0 := congrFun mx (⟨n,hn⟩:S)
      simp [z]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the low-rank branch a real unit combination has nonpositive signed tail. -/
theorem low_branch {k : Nat} {mu : Nat → ℝ} {t : ℝ} (ht : 0≤t)
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (diag : ∀ j, T (e j)=(mu j : ℂ) • e j) (J : (Fin (2*k) → ℝ) →ₗ[ℝ] H)
    (low : ¬LiLiuRank.rankAtLeast mu k t) :
    ∃ a : Fin (2*k) → ℝ, (∑ i, a i^2)=1 ∧
      (inner ℂ (J a) (T (J a))).re≤t*‖J a‖^2 ∧
      ∃ z : ℝ, HasSum (fun j => signed t (mu j)*‖inner ℂ (e j) (J a)‖^2) z ∧ z≤0 := by
  obtain ⟨a,unit,off⟩ := real_null_direction low
    (fun j => ((innerSL ℂ (e j)).toLinearMap.restrictScalars ℝ).comp J)
  have zero (j : Nat) (hj : t<mu j) : inner ℂ (e j) (J a)=0 := off j hj
  obtain ⟨z,series,_,_⟩:=interval ht T sym e mu diag (J a)
  refine ⟨a,unit,?_,z,series,?_⟩
  · have lhs:=LiLiuRank.spectral_sum T sym e mu diag (J a)
    have rhs:=(LiLiuRank.parseval e (J a)).mul_left t
    rw [←lhs.tsum_eq,←rhs.tsum_eq]
    apply lhs.summable.tsum_le_tsum _ rhs.summable
    intro j
    by_cases hj : t<mu j
    · simp [zero j hj]
    · exact mul_le_mul_of_nonneg_right (le_of_not_gt hj) (sq_nonneg _)
  · rw [←series.tsum_eq]
    apply tsum_nonpos
    intro j
    by_cases hj : t<mu j
    · simp [zero j hj]
    · apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      rw [signed,max_eq_right (by linarith : mu j-t≤0)]
      linarith [le_max_right (-mu j) 0]

end LiLiuRank.SignedTail
