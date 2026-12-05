import ShiftedBessel

namespace SignedDensity
open MeasureTheory AddCircle Finset GoldbachDensityCircle Filter Complex
open scoped Topology BigOperators
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private abbrev circle := AddCircle (1:ℝ)

/-- The published square-series proof extends to two different weights. -/
theorem product_coefficient {u v : Nat → ℂ} (hu : Summable (fun n => ‖u n‖))
    (hv : Summable (fun n => ‖v n‖)) (k : Nat) :
    fourierCoeff (fun x => positiveFrequencySeries u x * positiveFrequencySeries v x) (k:ℤ) =
      ∑ j∈range (k+1), u j*v (k-j) := by
  let b := fun n => ∑ j∈range (n+1), u j*v (n-j)
  have hb : Summable (fun n => ‖b n‖) := summable_norm_sum_mul_range_of_summable_norm hu hv
  have same : (fun x => positiveFrequencySeries u x * positiveFrequencySeries v x) = positiveFrequencySeries b := by
    funext x
    let a := fun n : Nat => u n * fourier (n:ℤ) x
    let d := fun n : Nat => v n * fourier (n:ℤ) x
    have ha : Summable (fun n => ‖a n‖) := by simpa [a] using hu
    have hd : Summable (fun n => ‖d n‖) := by simpa [d] using hv
    change (∑' n, a n) * (∑' n, d n) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hd]
    apply tsum_congr
    intro n
    dsimp only [b,positiveFrequencySeries]
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro j hj
    have h : (j:ℤ)+((n-j:Nat):ℤ)=n := by have := mem_range.mp hj; omega
    rw [←h,fourier_add]
    dsimp only [a,d]
    ring
  rw [same,series_coefficient_nat hb]

theorem shift_series (w : Nat → ℂ) (x d : circle) :
    positiveFrequencySeries w (x+d) = positiveFrequencySeries (fun n => w n*fourier (n:ℤ) d) x := by
  apply tsum_congr
  intro n
  change w n * fourier (n:ℤ) (x+d) = (w n*fourier (n:ℤ) d)*fourier (n:ℤ) x
  have add : fourier (n:ℤ) (x+d) = fourier (n:ℤ) x * fourier (n:ℤ) d := by
    simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]
  rw [add]; ring

noncomputable def twisted (n : Nat) (d : circle) : ℂ :=
  ∑ m∈range (n+1), ((ArithmeticFunction.vonMangoldt m*ArithmeticFunction.vonMangoldt (n-m):ℝ):ℂ)*fourier (m:ℤ) d

theorem damped_identity {X : ℝ} (hX : 1≤X) (n : Nat) (d : circle) :
    fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight X) (x+d) *
      positiveFrequencySeries (mangoldtWeight X) x) (n:ℤ) =
    (Real.exp (-(n:ℝ)/X):ℂ)*twisted n d := by
  simp only [shift_series (mangoldtWeight X) _ d]
  have h := mangoldtWeight_summable hX
  have h' : Summable (fun j => ‖mangoldtWeight X j*fourier (j:ℤ) d‖) := by simpa using h
  rw [product_coefficient h' h n,twisted,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j≤n := by have := mem_range.mp hj; omega
  have he : Real.exp (-(j:ℝ)/X)*Real.exp (-((n-j:Nat):ℝ)/X) = Real.exp (-(n:ℝ)/X) := by
    rw [←Real.exp_add,Nat.cast_sub hle]; congr 1; ring
  unfold mangoldtWeight
  push_cast
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  rw [←hc]; ring

end SignedDensity
