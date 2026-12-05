import RankCriterion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LiLiuRank.ControlledLine
open Finset InnerProductSpace
open scoped BigOperators InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

noncomputable def sumAtoms {ι : Type*} (S : Finset ι) (p : ι → ℝ) (v w : ι → H) :
    H →L[ℂ] H := ∑ i ∈ S, (p i : ℂ) • rankOne ℂ (v i) (w i)

theorem sumAtoms_norm {ι : Type*} (S : Finset ι) (p : ι → ℝ) (v w : ι → H) (M : ℝ)
    (nonneg : ∀ i∈S, 0≤p i) (hv : ∀ i∈S, ‖v i‖^2≤M) (hw : ∀ i∈S, ‖w i‖^2≤M) :
    ‖sumAtoms S p v w‖ ≤ M * ∑ i ∈ S, p i := by
  rw [sumAtoms,Finset.mul_sum]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nonneg i hi),norm_rankOne]
  have prod : ‖v i‖*‖w i‖≤M := by nlinarith [hv i hi,hw i hi,sq_nonneg (‖v i‖-‖w i‖)]
  simpa only [mul_comm M] using mul_le_mul_of_nonneg_left prod (nonneg i hi)

noncomputable def primeWeight (p : Nat) : ℝ := if p.Prime then Real.log p else 0
noncomputable def central (N : Nat) : Finset Nat := (Ico 1 N).filter fun (m : Nat) => (m:ℝ)/N ∈ Set.Icc (3/8:ℝ) (5/8)
noncomputable def massAt (N : Nat) : ℝ :=
  (∑ m ∈ central N, primeWeight m * primeWeight (N-m)) / N

private theorem weight_nonneg (m : Nat) : 0≤primeWeight m := by
  rw [primeWeight]; split
  next h => exact Real.log_nonneg (by exact_mod_cast h.one_le)
  next => exact le_rfl

/-- A mask in [0,1] includes Fu's two Perron weights and the unit condition. -/
noncomputable def coefficient (N : Nat) (mask : Nat → ℝ) (m : Nat) :=
  mask m * (primeWeight m * primeWeight (N-m)) / Real.sqrt ((m:ℝ)*(N-m:Nat))

theorem reflected_prime_norm (N : Nat) (hN : 0<N) (mask : Nat → ℝ)
    (hm : ∀ m∈central N, mask m∈Set.Icc (0:ℝ) 1) (h : Nat → H)
    (atom : ∀ n : Nat, 1≤n → ‖h n‖^2 ≤ 2*Real.pi) :
    ‖sumAtoms (central N) (coefficient N mask) h (fun m => h (N-m))‖ ≤
      (16*Real.pi/3)*massAt N := by
  have np : 0<(N:ℝ) := by exact_mod_cast hN
  have numbers {m : Nat} (inC : m∈central N) :
      (1≤m ∧ 1≤N-m) ∧ (3*(N:ℝ)/8≤(m:ℝ) ∧ 3*(N:ℝ)/8≤((N-m:Nat):ℝ)) := by
    obtain ⟨hi,interval⟩:=mem_filter.mp inC
    obtain ⟨one,small⟩:=mem_Ico.mp hi
    obtain ⟨lo,up⟩:=interval
    have ml:=(le_div_iff₀ np).mp lo
    have mu:=(div_le_iff₀ np).mp up
    rw [Nat.cast_sub small.le]
    exact ⟨⟨one,by omega⟩,by constructor <;> linarith⟩
  have cap {m : Nat} (inC : m∈central N) :
      coefficient N mask m ≤ (8/(3*(N:ℝ)))*(primeWeight m*primeWeight (N-m)) := by
    obtain ⟨_,lo,up⟩:=numbers inC
    have den : 3*(N:ℝ)/8 ≤ Real.sqrt ((m:ℝ)*((N-m:Nat):ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      rw [pow_two]
      exact mul_le_mul lo up (by positivity) (by positivity)
    have dp : 0 < Real.sqrt ((m:ℝ)*((N-m:Nat):ℝ)) := by linarith
    have nn := mul_nonneg (weight_nonneg m) (weight_nonneg (N-m))
    have scale : (3*(N:ℝ)/8)⁻¹ = 8/(3*N) := by field_simp
    calc coefficient N mask m ≤ 1*(primeWeight m*primeWeight (N-m)) / Real.sqrt ((m:ℝ)*((N-m:Nat):ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hm m inC).2 nn) dp.le
         _ ≤ (primeWeight m*primeWeight (N-m))/(3*N/8) := by
            rw [one_mul]; exact div_le_div_of_nonneg_left nn (by positivity) den
         _ = _ := by rw [div_eq_mul_inv,scale,mul_comm]
  have sum := Finset.sum_le_sum fun m (hm' : m∈central N) => cap hm'
  rw [←Finset.mul_sum] at sum
  have bound := sumAtoms_norm (central N) (coefficient N mask) h (fun m => h (N-m)) (2*Real.pi)
    (fun i hi => div_nonneg (mul_nonneg (hm i hi).1 (mul_nonneg (weight_nonneg _) (weight_nonneg _))) (Real.sqrt_nonneg _))
    (fun m hm' => atom m (numbers hm').1.1) (fun m hm' => atom _ (numbers hm').1.2)
  apply bound.trans
  unfold massAt
  have scaled := mul_le_mul_of_nonneg_left sum (by positivity : 0≤2*Real.pi)
  calc _ ≤ _ := scaled
       _ = _ := by field_simp; ring

/-- The outward-rounded bounds for the literal bump are A<0.000097 and E/A<22.581. -/
theorem small_vs_target {x A R c sigma k : ℝ} (hk : 1≤k) (hs : 0<sigma)
    (a0 : 0≤A) (a1 : A≤0.000097) (r0 : 0≤R) (r1 : R≤22.581)
    (c0 : 0<c) (c1 : c≤1.177) (small : x≤(16*Real.pi/3)*(A*sigma/(32*k))) :
    x < 0.017*(sigma/(4*Real.sqrt (c*(1+256*k^2*R)))) := by
  let U := c*(1+256*k^2*R)
  have kp : 0<k := by linarith
  have up : 0<U := by dsimp [U]; positivity
  have root : Real.sqrt U ≤ 83*k := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity,?_⟩
    have ksq : 1≤k^2 := by nlinarith [sq_nonneg (k-1)]
    have h0 := mul_le_mul_of_nonneg_left r1 (by positivity : 0≤256*k^2)
    have h1 := mul_le_mul c1 (show 1+256*k^2*R≤(1+256*22.581)*k^2 by linarith) (by positivity) (by norm_num)
    dsimp [U]
    nlinarith [h1]
  change x < 0.017*(sigma/(4*Real.sqrt U))
  by_cases neg : x<0
  · exact neg.trans (by positivity)
  have hmul : x*(32*k)≤(16*Real.pi/3)*(A*sigma) := by
    apply (le_div_iff₀ (by positivity : 0<32*k)).1
    simpa only [mul_div_assoc] using small
  have pa := mul_le_mul Real.pi_lt_d2.le a1 a0 (by norm_num)
  have pay := mul_le_mul_of_nonneg_right pa hs.le
  have xx := mul_le_mul_of_nonneg_left root (le_of_not_gt neg)
  rw [←mul_div_assoc]
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith

/-- After removing an r-dimensional approximation to the atom curve, Bessel
bounds the sum over any number of orthonormal directions by the squared residual norm. -/
theorem bessel_cross {q : Nat} {v : Fin q → H} (on : Orthonormal ℂ v)
    (x y : H) (D : ℝ) (hx : ‖x‖^2≤D) (hy : ‖y‖^2≤D) :
    ∑ i, ‖inner ℂ (v i) x‖ * ‖inner ℂ (v i) y‖ ≤ D := by
  have a := on.sum_inner_products_le (s:=Finset.univ) x
  have b := on.sum_inner_products_le (s:=Finset.univ) y
  have z : ∑ i, 2*(‖inner ℂ (v i) x‖*‖inner ℂ (v i) y‖) ≤
      ∑ i, (‖inner ℂ (v i) x‖^2+‖inner ℂ (v i) y‖^2) :=
    Finset.sum_le_sum (fun i _ => by nlinarith [sq_nonneg (‖inner ℂ (v i) x‖-‖inner ℂ (v i) y‖)])
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at z
  linarith

end LiLiuRank.ControlledLine
