import SampledWindow
import FrozenCenter
import FrontierModel.ModelMajorAux1
import Conjectures.Goldbach.DeepThreeQuartersFromFareyError

namespace SignedDensity
open Finset FrontierModel LiLiuRank.SignedBinFacts
open scoped BigOperators

noncomputable def logPrice (R : Nat) : ℝ :=
  (1+Real.log R/Real.log 2)*(1+Real.log R)

theorem model_weight_log {R d : Nat} (r1 : 0<R) (d1 : 0<d) : |modelWeight R d|≤logPrice R := by
  let P:=1+Real.log R/Real.log 2
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have p0 : 0≤P := by dsimp [P]; positivity [Real.log_natCast_nonneg R]
  have hb (n : Nat) (hn : n∈Icc 1 R) : (n:ℝ)/(n.totient:ℝ)≤P := by
    obtain ⟨lo,hi⟩:=mem_Icc.mp hn
    apply (Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le n lo).trans
    exact add_le_add_right (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast lo : 0<(n:ℝ))
      (by exact_mod_cast hi)) l2.le) 1
  have harmonic : ∑ j∈Icc 1 (R/d),(j:ℝ)⁻¹≤1+Real.log R := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self R d))
      (fun n _ _=>inv_nonneg.mpr (Nat.cast_nonneg n))).trans
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log R
  have hμ (n : Nat) : |((ArithmeticFunction.moebius n:ℤ):ℝ)|≤1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=n)
  have raw : |modelWeight R d|≤∑ q∈(Icc 1 R).filter (d∣·), (d:ℝ)/(q:ℝ)*P := by
    unfold modelWeight
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg d)]
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Nat.cast_nonneg d)).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    have ii := (mem_filter.mp hn).1
    have nz : 0<(n:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp ii).1
    have φ : 0<(n.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp ii).1)
    rw [abs_div,abs_mul,abs_of_pos φ]
    have uk := mul_le_one₀ (hμ n) (abs_nonneg _) (hμ (n/d))
    calc _ ≤ (d:ℝ)*(1/(n.totient:ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right uk φ.le) (Nat.cast_nonneg _)
         _ = ((d:ℝ)/n)*((n:ℝ)/n.totient) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (hb n ii) (by positivity)
  apply raw.trans
  rw [ModelMajor.sum_filter_dvd_Icc d R d1]
  calc _ = ∑ j∈Icc 1 (R/d), P*(j:ℝ)⁻¹ := by
             apply sum_congr rfl
             intro j hj
             have dp : (d:ℝ)≠0 := by exact_mod_cast d1.ne'
             have jp : (j:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_Icc.mp hj).1)
             rw [Nat.cast_mul];field_simp
       _ = _ := (mul_sum ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_left harmonic p0

theorem model_total_log {R : Nat} (r1 : 0<R) : weightMass R≤(R:ℝ)*logPrice R := by
  unfold weightMass weightTotal
  apply (sum_le_sum (fun j hj=>model_weight_log r1 (mem_Icc.mp hj).1)).trans_eq
  simp

noncomputable def binCovariance (N R l : Nat) (i : Fin (2*l)) : ℝ :=
  (∑ m∈Ioc 0 (N-1),(bump l i ((m:ℝ)/N))^2*(remainder R m*remainder R (N-m)))/N

private theorem join_errors {f c m s n σ core δ v : ℝ}
    (hs : 0 ≤ s) (hσ : 0 ≤ σ) (hd : 0 ≤ δ)
    (hcore : |f-c-m*s|≤core) (hmatch : |m-σ|≤δ) (hsample : |s-n|≤v) :
    |f-c-n*σ|≤core+δ*(n+v)+σ*v := by
  have se : s≤n+v := by linarith [(abs_le.mp hsample).2]
  calc _ = |(f-c-m*s)+(m-σ)*s+σ*(s-n)| := by congr 1;ring
       _ ≤ |f-c-m*s|+|(m-σ)*s|+|σ*(s-n)| :=
          (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
       _ ≤ _ := by
         rw [abs_mul,abs_mul,abs_of_nonneg hs,abs_of_nonneg hσ]
         exact add_le_add (add_le_add hcore (mul_le_mul hmatch se hs hd))
           (mul_le_mul_of_nonneg_left hsample hσ)

/-- Fully finite error budget with the exact singular series and the original frozen bin. -/
theorem actual_window_budget (grh : GRH) {ε : ℝ} (he : 0<ε) :
    ∃ C K H : ℝ, 1≤C ∧ 0<K ∧ 0<H ∧
    ∀ {X N R l : Nat}, 2≤X → N≤X → 0<N → Even N → 0<R → (R:ℝ)≤Real.sqrt X → 0<l →
    ∀ i : Fin (2*l), let v:=K*(l:ℝ)^2
      let W:=weightMass R
      |(N:ℝ)*binMass N l i-(N:ℝ)*binCovariance N R l i-(N:ℝ)*sigma N| ≤
        2*v*(2*W*(C*Real.sqrt X*(XL X)^2+W)+W^2) +
        (H*(N:ℝ)^ε/Real.sqrt R)*((N:ℝ)+v)+sigma N*v := by
  obtain ⟨C,hC,F⟩:=frozen_centering grh
  obtain ⟨K,hK,S⟩:=frozen_sum_and_variation
  obtain ⟨H,hH,M⟩:=true_singular_rate he
  refine ⟨C,K,H,hC,hK,hH,?_⟩
  intro X N R l x2 nx np even rp small lp i v W
  let w:= fun m : Nat=>(bump l i ((m:ℝ)/N))^2
  obtain ⟨total,var⟩:=S np lp i
  have cc:=F x2 nx np small lp i
  have ap0 : 0≤C := by linarith
  have mass0 : 0≤weightMass R := sum_nonneg (fun _ _=>abs_nonneg _)
  have cost : 0≤2*weightMass R*(C*Real.sqrt X*(XL X)^2+weightMass R)+(weightMass R)^2 := by positivity
  have strong := cc.trans (mul_le_mul_of_nonneg_right var cost)
  have sum0 : 0≤∑ m∈Ioc 0 (N-1), w m := sum_nonneg (fun m _=>sq_nonneg _)
  have nr : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr np.ne'
  rw [binCovariance,mul_comm (N:ℝ) (_/_),div_mul_cancel₀ _ nr]
  exact join_errors sum0 (zero_le_one.trans (sigma_lower N)) (by positivity)
    (by simpa only [v,W,w,mul_assoc] using strong) (M N R np even rp) total

#print axioms model_total_log
#print axioms actual_window_budget
end SignedDensity
