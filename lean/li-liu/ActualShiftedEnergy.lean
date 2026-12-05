import ProductPhase
import Conjectures.Goldbach.LiLiuSquareRootExceptionalSet

/- Apache-2.0. Cutoff construction adapted from GrhGoldbachExceptionDensity
and scalar minor-profile estimates from LiLiuSquareRootExceptionalSet at
5434804ef. The extra upper cutoff and translated coefficient theorem below
are used for the frozen moving weights. -/
namespace SignedDensity
open ArithmeticFunction Complex Finset MeasureTheory AddCircle Filter
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer GoldbachSquareRootLog
open scoped Topology BigOperators
private instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem explicit_cutoffs (P₀ : ℕ) : ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
    ∃ M Q : ℕ, P₀ ≤ Q ∧ 0 < Q ∧ Q ≤ M ∧ (M:ℝ) ≤ Real.sqrt X ∧
      2*(Q:ℝ)*Q < X ∧ 1/((M:ℝ)+1) ≤ 2/Real.sqrt X ∧ (Q:ℝ)/X ≤ 2/Real.sqrt X ∧
      X ≤ (Q:ℝ)^4 ∧ X/(Q:ℝ) ≤ X^(3/4:ℝ) ∧ (Q:ℝ)≤2*X^(1/4:ℝ) := by
  refine ⟨max 256 ((P₀:ℝ)^4), (show (1:ℝ) ≤ 256 by norm_num).trans (le_max_left ..), ?_⟩
  intro X hcut
  have hX := (le_max_left 256 ((P₀:ℝ)^4)).trans hcut
  have hP := (le_max_right 256 ((P₀:ℝ)^4)).trans hcut
  have hX' : 0<X := by linarith
  let s := Real.sqrt X
  let t := Real.sqrt s
  let M := ⌊s⌋₊
  let Q := ⌊t⌋₊+1
  have hs : s^2=X := Real.sq_sqrt hX'.le
  have hs₀ : 0<s := Real.sqrt_pos.mpr hX'
  have ht : t^2=s := Real.sq_sqrt hs₀.le
  have ht₀ : 0<t := Real.sqrt_pos.mpr hs₀
  have ht4 : t^4 = X := by calc
    _ = (t^2)^2 := by ring
    _ = _ := by rw [ht,hs]
  have ht4le : 4 ≤ t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    norm_num; linarith only [ht4,hX]
  have hQ : t<(Q:ℝ) := by simpa [Q] using Nat.lt_floor_add_one t
  have hQ' : (Q:ℝ)≤t+1 := by simpa [Q] using add_le_add_left (Nat.floor_le ht₀.le) 1
  have hQ₀ : 0<Q := by dsimp [Q]; omega
  have hQM : Q≤M := Nat.le_floor (hQ'.trans (by nlinarith only [ht,ht4le,sq_nonneg (t-2)]))
  have hPQ : (P₀:ℝ)≤t := by
    apply le_of_pow_le_pow_left₀ (by decide : 4≠0) ht₀.le
    rw [ht4]; exact hP
  have hsmall : 2*(Q:ℝ)*Q < X := by
    have hh : (Q:ℝ)^2 ≤ (t+1)^2 := pow_le_pow_left₀ (by positivity) hQ' 2
    have hh' : 2*(t+1)^2 ≤ 4*s := by nlinarith only [ht,ht4le,sq_nonneg (t-3)]
    have hs4 : 4<s := by nlinarith only [ht,ht4le,sq_nonneg (t-2)]
    nlinarith only [hh,hh',hs,mul_pos hs₀ (sub_pos.mpr hs4)]
  have hsM : s < (M:ℝ)+1 := Nat.lt_floor_add_one s
  have hQle : (Q:ℝ) ≤ s := (Nat.cast_le.mpr hQM).trans (Nat.floor_le hs₀.le)
  have htPow : t = X^(1/4:ℝ) := by
    dsimp [t,s]; rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hX'.le]; norm_num
  have hxPow : X / t = X^(3/4:ℝ) := by
    rw [htPow, show (3/4:ℝ) = 1-1/4 by norm_num, Real.rpow_sub hX',Real.rpow_one]
  refine ⟨M,Q,by exact_mod_cast hPQ.trans hQ.le,hQ₀,hQM,Nat.floor_le hs₀.le,hsmall,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_iff₀ (by positivity) hs₀).2 (by linarith only [hsM,show 0 ≤ (M:ℝ) by positivity])
  · apply (div_le_div_iff₀ hX' hs₀).2
    nlinarith only [mul_le_mul_of_nonneg_right hQle hs₀.le,hs,hX'.le]
  · rw [← ht4]; exact pow_le_pow_left₀ ht₀.le hQ.le 4
  · rw [← hxPow]; exact div_le_div_of_nonneg_left hX'.le ht₀ hQ.le

  · rw [←htPow]; linarith only [hQ',ht4le]

private theorem one_le_logScale {X : ℝ} (hX : 1 ≤ X) : 1 ≤ logScale X := by
  unfold logScale
  linarith [Real.log_nonneg hX]

private theorem totient_ratio_log {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqx : (q : ℝ) ≤ X) : (q : ℝ) / q.totient ≤ 2 * logScale X := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hl₂ : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlx := Real.log_nonneg hX
  have hlog : Real.log q / Real.log 2 ≤ 2 * Real.log X := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith only [Real.log_le_log hq0 hqx,
      mul_nonneg hlx (show 0 ≤ Real.log 2 - 1 / 2 by linarith)]
  have hr := Conjectures.Goldbach.DeepThreeQuartersFromFareyError_aux.totient_ratio_le q hq
  unfold logScale
  linarith

private theorem minor_profile_log {X : ℝ} {q Q : ℕ} {b : ℝ} (hX : 1 ≤ X)
    (hq : 0 < q) (hQ : 0 < Q) (hqx : (q : ℝ) ≤ X)
    (hsize : X / (Q : ℝ) ≤ X ^ (3 / 4 : ℝ))
    (hmin : Q < q ∨ (Q : ℝ) < (q : ℝ) * X * |b|) :
    ‖majorProfile X q b‖ ≤ 2 * X ^ (3 / 4 : ℝ) * logScale X := by
  have hp : 0 < X := by linarith
  calc
    _ ≤ ((q : ℝ) / q.totient) * (X / (Q : ℝ)) := minor_profile_le_ratio hp hq hQ hmin
    _ ≤ (2 * logScale X) * X ^ (3 / 4 : ℝ) :=
      mul_le_mul (totient_ratio_log hX hq hqx) hsize (by positivity)
        (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_logScale hX)))
    _ = _ := by ring

private theorem difference_energy (F V : AddCircle (1:ℝ) → ℂ)
    (fmem : MemLp F 2 haarAddCircle) (vmem : MemLp V 2 haarAddCircle) :
    (∫ x, ‖V x‖^2 ∂haarAddCircle) ≤
      2*((∫ x, ‖F x+V x‖^2 ∂haarAddCircle)+(∫ x, ‖F x‖^2 ∂haarAddCircle)) := by
  have both : Integrable (fun x => ‖F x+V x‖^2) haarAddCircle := (fmem.add vmem).norm.integrable_sq
  rw [←integral_add both fmem.norm.integrable_sq,←integral_const_mul]
  apply integral_mono vmem.norm.integrable_sq ((both.add fmem.norm.integrable_sq).const_mul _)
  intro x
  change ‖V x‖^2≤2*(‖F x+V x‖^2+‖F x‖^2)
  have p := norm_sub_le (F x+V x) (F x)
  rw [add_sub_cancel_left] at p
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) p 2,sq_nonneg (‖F x+V x‖-‖F x‖)]

noncomputable abbrev model (X : ℝ) (Q : Nat) := arcModel X (Q:ℝ) Q (majorProfile X)

theorem actual_shifted_energy
    (grh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2) :
    ∃ C X₀ : ℝ, 0<C ∧ ∀ X : Nat, X₀≤(X:ℝ) → ∃ Q : Nat,
      0<Q ∧ (X:ℝ)≤(Q:ℝ)^4 ∧ (Q:ℝ)≤2*(X:ℝ)^(1/4:ℝ) ∧ 2*(Q:ℝ)*Q<X ∧
      ∀ d : AddCircle (1:ℝ),
      (∑ n∈range (X+1), ‖(Real.exp (-(n:ℝ)/X):ℂ)*twisted n d -
         fourierCoeff (fun x => model X Q (x+d) * model X Q x) (n:ℤ)‖^2) ≤
         C*(X:ℝ)^(5/2:ℝ)*(logScale X)^4 := by
  obtain ⟨A,a0,local_est⟩:=rational_arc_log grh
  obtain ⟨Y,y1,cut⟩:=explicit_cutoffs 1
  let C := 2*(A+2)^2*(14+8*Real.pi)
  refine ⟨C,max 256 Y,by dsimp [C]; positivity,?_⟩
  intro X hx
  have big : (256:ℝ)≤X := (le_max_left ..).trans hx
  have h1 : (1:ℝ)≤X := by linarith
  have xp : 0<(X:ℝ) := by linarith
  obtain ⟨M,Q,_,hq,qm,ms,sep,hd,hw,hp,hsize,qhi⟩:=cut X ((le_max_right ..).trans hx)
  have qs := (Nat.cast_le.mpr qm).trans ms
  have qX : (Q:ℝ)≤X := qs.trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))
  let S := (X:ℝ)^(3/4:ℝ)*logScale X
  let F := positiveFrequencySeries (mangoldtWeight X)
  let V := model X Q
  have s0 : 0≤S := mul_nonneg (Real.rpow_nonneg xp.le _) (zero_le_one.trans (one_le_logScale h1))
  have uniform := global_error_of_rational_approximations F (majorProfile X)
      xp (Nat.cast_nonneg Q) sep (hq.trans_le qm) qm hd hw (show 0≤2*S by positivity) (A:=A*S)
      (fun i hi b hb => by
        obtain ⟨qpos, qmax, _, cop⟩:=mem_majorArcIndices.mp hi
        simpa only [S,mul_assoc,F] using local_est X i b big qpos cop ((Nat.cast_le.mpr qmax).trans ms) hb)
      (fun i hi b _ hm => by
        obtain ⟨qpos,qmax,_,_⟩:=mem_majorArcIndices.mp hi
        simpa only [S,mul_assoc] using minor_profile_log h1 qpos hq
          (((Nat.cast_le.mpr qmax).trans ms).trans (Real.sqrt_le_self_iff.mpr (Or.inr h1))) hsize hm)
  refine ⟨Q,hq,hp,qhi,sep,?_⟩
  intro d
  have hf : MemLp F 2 haarAddCircle :=
    (series_continuous (mangoldtWeight_summable h1)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv : MemLp V 2 haarAddCircle := arcModel_memLp _ _ _ _ (majorProfile_continuous xp) _
  have shifted := shifted_bessel (range (X+1)) d F V hf hv (show 0≤A*S+2*S by positivity) uniform
  change (∑ n∈range (X+1), ‖fourierCoeff (fun x => positiveFrequencySeries (mangoldtWeight X) (x+d)*
    positiveFrequencySeries (mangoldtWeight X) x) (n:ℤ) - _‖^2) ≤ _ at shifted
  simp_rw [damped_identity h1] at shifted
  have fcost : (∫ x, ‖F x‖^2 ∂haarAddCircle) ≤ 2*((X:ℝ)*(logScale X)^2) := by
    apply (mangoldt_series_energy h1).trans
    change (logScale X)^2*((X:ℝ)+1)≤_
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (logScale X))]
  have total := combined_arc_energy_log h1 qX sep
  have vcost := difference_energy F V hf hv
  change (∫ x, ‖F x+V x‖^2 ∂haarAddCircle) ≤ _ at total
  have sumcost : (∫ x, ‖F x‖^2 ∂haarAddCircle)+(∫ x, ‖V x‖^2 ∂haarAddCircle)≤
      (14+8*Real.pi)*((X:ℝ)*logScale X^2) := by linarith
  have conv : ((X:ℝ)^(3/4:ℝ))^2*(X:ℝ)=(X:ℝ)^(5/2:ℝ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul xp.le,show (5/2:ℝ)=3/4*2+1 by ring,
      Real.rpow_add xp,Real.rpow_one]
    norm_num
  apply shifted.trans
  calc _ ≤ 2*(A*S+2*S)^2*((14+8*Real.pi)*((X:ℝ)*logScale X^2)) :=
             mul_le_mul_of_nonneg_left sumcost (by positivity)
       _ = _ := by rw [←conv]; dsimp only [C,S]; ring

#print axioms actual_shifted_energy
end SignedDensity
