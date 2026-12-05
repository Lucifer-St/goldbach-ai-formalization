import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace SignedDensity
open Finset
open scoped BigOperators

/-- Rows may all use different Fourier weights. The same column envelope is
what makes the bound valid after selecting a different offending bin per row. -/
theorem moving_weight_energy {ι κ : Type*} (S : Finset ι) (F : Finset κ)
    (W : κ → ℝ) (c D : ι → κ → ℂ) (E : ℝ) (w0 : ∀ j∈F, 0≤W j)
    (env : ∀ n∈S, ∀ j∈F, ‖c n j‖≤W j)
    (energy : ∀ j∈F, ∑ n∈S, ‖D n j‖^2≤E) :
    (∑ n∈S, ‖∑ j∈F, c n j*D n j‖^2) ≤ (∑ j∈F, W j)^2*E := by
  have point (n : ι) (hn : n∈S) :
      ‖∑ j∈F, c n j*D n j‖^2 ≤ (∑ j∈F,W j) * (∑ j∈F,W j*‖D n j‖^2) := by
    have first : ‖∑ j∈F, c n j*D n j‖ ≤ ∑ j∈F,W j*‖D n j‖ := by
      apply (norm_sum_le ..).trans
      exact sum_le_sum (fun j hj => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (env n hn j hj) (norm_nonneg _))
    apply (pow_le_pow_left₀ (norm_nonneg _) first 2).trans
    apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
    · intro j hj; exact w0 j hj
    · intro j hj; exact mul_nonneg (w0 j hj) (sq_nonneg _)
    · intro j _; ring
  have nonneg := sum_nonneg w0
  calc
    _ ≤ ∑ n∈S, (∑ j∈F,W j)*(∑ j∈F,W j*‖D n j‖^2) := sum_le_sum point
    _ = (∑ j∈F,W j)*(∑ j∈F,W j*(∑ n∈S, ‖D n j‖^2)) := by
      rw [←mul_sum,Finset.sum_comm]
      simp only [mul_sum]
    _ ≤ (∑ j∈F,W j)*(∑ j∈F,W j*E) := by
      apply mul_le_mul_of_nonneg_left _ nonneg
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (energy j hj) (w0 j hj)
    _ = _ := by rw [←sum_mul]; ring

/-- One bad bin implies a full size error once the (complex) major model
has been identified to a smaller deterministic tolerance. -/
theorem deficit {full main error : ℂ} {scale sigma observed tolerance : ℝ}
    (sp : 0<scale) (ss : 1≤sigma) (obs : full.re=scale*observed)
    (bad : observed≤7*sigma/8) (matchMajor : ‖main-(scale*sigma:ℝ)‖ ≤ tolerance)
    (tail : ‖(full-main)-error‖ ≤ tolerance) (paid : 32*tolerance≤scale) :
    scale/16 ≤ ‖error‖ := by
  have a := Complex.abs_re_le_norm (main-(scale*sigma:ℝ))
  have b := Complex.abs_re_le_norm ((full-main)-error)
  have e := Complex.abs_re_le_norm error
  simp only [Complex.sub_re,Complex.ofReal_re] at a b
  have x := (abs_le.mp (a.trans matchMajor)).1
  have y := (abs_le.mp (b.trans tail)).1
  have y' := (abs_le.mp (b.trans tail)).2
  have z := (abs_le.mp e).1
  nlinarith [mul_le_mul_of_nonneg_left bad sp.le,mul_le_mul_of_nonneg_left ss sp.le]

theorem count_bad {ι κ : Type*} [DecidableEq ι] (S B : Finset ι) (F : Finset κ)
    (W : κ → ℝ) (c D : ι → κ → ℂ) (E price : ℝ) (p0 : 0≤price)
    (sub : B⊆S) (w0 : ∀ j∈F, 0≤W j)
    (env : ∀ n∈S, ∀ j∈F, ‖c n j‖≤W j)
    (energy : ∀ j∈F, ∑ n∈S, ‖D n j‖^2≤E)
    (large : ∀ n∈B, price≤‖∑ j∈F,c n j*D n j‖) :
    (B.card:ℝ)*price^2 ≤ (∑ j∈F,W j)^2*E :=
  calc
    _ = ∑ _n∈B, price^2 := by simp
    _ ≤ ∑ n∈B, ‖∑ j∈F,c n j*D n j‖^2 := sum_le_sum fun n hn => pow_le_pow_left₀ p0 (large n hn) 2
    _ ≤ ∑ n∈S, ‖∑ j∈F,c n j*D n j‖^2 := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := moving_weight_energy S F W c D E w0 env energy

end SignedDensity
