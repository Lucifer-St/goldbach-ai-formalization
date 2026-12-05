import SignedTailGeometry
import LowRankDirection

namespace LiLiuRank.SignedTail
open Finset Complex
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fu's real/imaginary splitting extends the diagonal arithmetic formula
for the disjoint bumps to complex coefficient vectors. Consequently each bin
gives a *complex* trial dimension when all bin masses lie below the threshold. -/
theorem no_good_bin_forces_full_dimension {n : Nat} {mu : Nat → ℝ} {t sigma : ℝ}
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (diag : ∀ j, T (e j)=(mu j : ℂ) • e j) (J : (Fin n → ℂ) →ₗ[ℂ] H)
    (G : Fin n → ℝ)
    (raw : ∀ a, (inner ℂ (J a) (T (J a))).re = ∑ i, ‖a i‖^2*(sigma-G i))
    (price : ∀ a, t*‖J a‖^2 ≤ (sigma/8)*∑ i, ‖a i‖^2)
    (bad : ∀ i, G i < 7*sigma/8) :
    LiLiuRank.rankAtLeast mu n t := by
  apply LiLiuRank.rank_of_positive_trial T sym e diag J
  intro a nz
  obtain ⟨i,ne⟩ : ∃ i, a i≠0 := by
    by_contra! h
    exact nz (funext h)
  rw [raw]
  apply (price a).trans_lt
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j _
    rw [mul_comm (sigma/8)]
    exact mul_le_mul_of_nonneg_left (by linarith [bad j]) (sq_nonneg _)
  · refine ⟨i,mem_univ _,?_⟩
    rw [mul_comm (sigma/8)]
    exact mul_lt_mul_of_pos_left (by linarith [bad i]) (sq_pos_of_pos (norm_pos_iff.mpr ne))

theorem bin_of_rank_below_twice {k : Nat} {mu : Nat → ℝ} {t sigma : ℝ}
    (T : H →L[ℂ] H) (sym : IsSelfAdjoint T) (e : HilbertBasis Nat ℂ H)
    (diag : ∀ j, T (e j)=(mu j:ℂ) • e j) (J : (Fin (2*k) → ℂ) →ₗ[ℂ] H)
    (G : Fin (2*k) → ℝ)
    (raw : ∀ a, (inner ℂ (J a) (T (J a))).re = ∑ i, ‖a i‖^2*(sigma-G i))
    (price : ∀ a, t*‖J a‖^2 ≤ (sigma/8)*∑ i, ‖a i‖^2)
    (few : ¬LiLiuRank.rankAtLeast mu (2*k) t) :
    ∃ i, 7*sigma/8 ≤ G i := by
  by_contra! bad
  exact few (no_good_bin_forces_full_dimension T sym e diag J G raw price bad)

theorem budget_below_eighth {c D sigma : ℝ} (hc : 0<c) (hD : 16/15 ≤ D) (hs : 0≤sigma) :
    sigma/(4*(c*(1+D))) * (c*(3/4+17*D/64)) ≤ sigma/8 := by
  have d0 : 0≤D := by linarith
  have divp : 0<4*(c*(1+D)) := by positivity
  rw [div_mul_eq_mul_div,div_le_div_iff₀ divp (by norm_num)]
  nlinarith [mul_nonneg (mul_nonneg hs hc.le) (show 0≤15*D-16 by linarith)]

end LiLiuRank.SignedTail
