import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two steps of the argument at the low spectral edge.
On a finite doubling orbit, d is the numerator of distance to an integer.
In the projection estimate i indexes real Walsh coefficients, a indexes
the real parts of the demodulated rational characters including their weights.
The analytic estimates for the residual and eigenfunction defects are inputs. -/
open Finset Filter
namespace PrimeEdge

/-- If positive cosines force doubling, no path of length n can stay positive
when every distance numerator lies between 1 and 2^n - 1. -/
theorem exits {A : Type*} (σ : A ≃ A) (d : A → ℕ) (u : A → ℝ)
    (hd : ∀ a, 1 ≤ d a)
    (step : ∀ a, 0 < u a → d (σ a) = 2 * d a)
    (n : ℕ) (upper : ∀ a, d a < 2^n) (a : A) :
    ∃ j ∈ range n, u (σ^[j] a) ≤ 0 := by
  by_contra! h
  have grow : ∀ j ≤ n, 2^j ≤ d (σ^[j] a) := by
    intro j
    induction j with
    | zero => intro _; simpa using hd a
    | succ j ih =>
      intro hle
      rw [Function.iterate_succ_apply', step _ (h j (mem_range.mpr hle)), pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (ih (Nat.le_of_succ_le hle))
  exact (upper _).not_ge (grow n le_rfl)

/-- The orbit average is at most 1 - 1/n, with denominators cleared. -/
theorem orbit_gap {A : Type*} [Fintype A] (σ : A ≃ A) (d : A → ℕ) (u : A → ℝ)
    (hd : ∀ a, 1 ≤ d a) (hu : ∀ a, u a ≤ 1)
    (step : ∀ a, 0 < u a → d (σ a) = 2 * d a)
    (n : ℕ) (upper : ∀ a, d a < 2^n) :
    (Fintype.card A : ℝ) ≤ n * ∑ a, (1 - u a) := by
  have perm (j : ℕ) : ∑ a, (1 - u (σ^[j] a)) = ∑ a, (1 - u a) := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp_rw [Function.iterate_succ_apply]
      exact (Equiv.sum_comp σ (fun a => 1 - u (σ^[j] a))).trans ih
  have below (a : A) : 1 ≤ ∑ j ∈ range n, (1 - u (σ^[j] a)) := by
    obtain ⟨j,hj,he⟩ := exits σ d u hd step n upper a
    exact (show (1:ℝ) ≤ 1 - u (σ^[j] a) by linarith).trans
      (single_le_sum (f := fun l => 1 - u (σ^[l] a)) (fun i _ => sub_nonneg.mpr (hu _)) hj)
  have bound := sum_le_sum (s := (univ : Finset A)) (fun a _ => below a)
  rw [sum_comm (s := (univ : Finset A)) (t := range n)] at bound
  simpa [perm, mul_sub] using bound

/-- A finite projection bound. The coefficient of the approximation error
is independent of the number of terms in the rational model. -/
theorem projection {ι A : Type*} (I : Finset ι) (S : Finset A)
    (f μ : ι → ℝ) (g : A → ι → ℝ) (c : A → ℝ) (t : ℝ) (ht : 0 < t)
    (hl : ∀ i ∈ I, 1-2*t ≤ μ i) (hc : ∀ a ∈ S, c a ≤ 1-4*t) :
    (2*t)^2 * (∑ i ∈ I, f i ^ 2) ≤
    2*(2*t)^2 * (∑ i ∈ I, (f i - ∑ a ∈ S, g a i)^2) +
    2*(S.card : ℝ) * ∑ i ∈ I, ∑ a ∈ S, ((μ i - c a)*g a i)^2 := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hcs : (∑ a ∈ S, g a i)^2 ≤ (S.card : ℝ) * ∑ a ∈ S, (g a i)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun a => g a i)
  have gaps : (2*t)^2 * (∑ a ∈ S, (g a i)^2) ≤ ∑ a ∈ S, ((μ i - c a)*g a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    rw [mul_pow (μ i - c a) (g a i)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 2*t ≤ μ i - c a by linarith [hl i hi, hc a ha]) 2) (sq_nonneg _)
  have diff := sq_nonneg (f i - 2 * ∑ a ∈ S, g a i)
  linarith only [mul_le_mul_of_nonneg_left hcs (sq_nonneg (2*t)),
    mul_le_mul_of_nonneg_left gaps (Nat.cast_nonneg (α:=ℝ) S.card),
    mul_nonneg (sq_nonneg (2*t)) diff]

/-- Residual squared mass at most B in limsup, and weighted total
eigenfunction defect tending to zero, give low mass at most 2B in limsup.
For each fixed t the finite rational model is chosen before k tends to infinity. -/
theorem transfer (energy residual defect : ℕ → ℝ) (B t : ℝ) (ht : 0 < t)
    (proj : ∀ k, (2*t)^2 * energy k ≤ 2*(2*t)^2 * residual k + defect k)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, residual k ≤ B + ε)
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, defect k ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, energy k ≤ 2*B + ε := by
  intro ε hε
  filter_upwards [hr (ε/4) (by positivity), hd ((2*t)^2 * ε/2) (by positivity)] with k hk he
  apply le_of_mul_le_mul_left _ (show 0 < (2*t)^2 by positivity)
  linarith only [proj k, he, mul_le_mul_of_nonneg_left hk (sq_nonneg (2*t))]

end PrimeEdge
#print axioms PrimeEdge.orbit_gap
#print axioms PrimeEdge.projection
#print axioms PrimeEdge.transfer
