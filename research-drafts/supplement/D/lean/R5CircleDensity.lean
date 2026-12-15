import Mathlib
import Conjectures.Goldbach.EstermannAlmostAllPolylog
import R5CircleDense

/-
  A quantitative almost-all result for the predecessor-circle spectrum.
  This is not the frozen universal theorem and is not an official submission.

  The window, block and covering arguments below adapt SaladDay's
  EstermannAlmostAllPolylog, commit ac41bbe8ac44ac9c837f8f04ea7d082446efbba5
  in CGandGameEngineLearner/goldbach-proofs (Apache 2.0), in particular
  the TranswarpDrive Fourier calculation in PR 158, revision
  d03fe72a521e7e8e5e06447bc0bae3a1d34465d8.
  Changes: replace missing representations by failures of the spectral
  bound, upper-bound the non-vanishing Fourier coefficient by the weighted
  count, and change the energy constants accordingly.
-/

open Finset Filter MeasureTheory
open scoped Topology BigOperators Classical
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open GoldbachMajorArc BulkCircle
namespace SpectrumDensity
noncomputable section

def fails (n : ℕ) : Prop :=
  3 * (PredecessorRadii.radii (PredecessorRadii.prev n)).card <
    (PredecessorRadii.reps n).card^2

def misses (x : ℕ) := (target x).filter fails

theorem fail_mass :
    ∀ᶠ n : ℕ in atTop, fails n →
      ((PredecessorRadii.reps n).card:ℝ) * Real.log ((2*n:ℕ):ℝ)^2 ≤ (n:ℝ)/100000 := by
  have hj := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp PredecessorRadii.logarithm
  filter_upwards [PredecessorRadii.dense_case, PredecessorRadii.logarithm.eventually
    (eventually_ge_atTop 1),hj.eventually (eventually_ge_atTop 100000)]
    with n hd hL hJ
  intro hf
  let M : ℝ := (PredecessorRadii.reps n).card
  let L : ℝ := Real.log ((2*n:ℕ):ℝ)
  have hl : 1 ≤ L := hL
  have hq : 100000 ≤ L^(1/4:ℝ) := hJ
  change M * L^2 ≤ (n:ℝ)/100000
  by_contra! hsmall
  have hn : (n:ℝ) ≤ M*L^2*L^(1/4:ℝ) := by
    have hm : 0 ≤ M := Nat.cast_nonneg _
    exact le_trans (by linarith : (n:ℝ) ≤ M*L^2*100000)
      (mul_le_mul_of_nonneg_left hq (by positivity))
  have hs : (L^(1/4:ℝ))^2 = Real.sqrt L := by
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hl),Real.sqrt_eq_rpow]
    norm_num
  have hlarge : (n:ℝ)^2 ≤ M^2*L^4*Real.sqrt L := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2).trans_eq ?_
    rw [← hs]; ring
  have h := hd hlarge
  unfold fails at hf
  exact (not_lt_of_ge (by exact_mod_cast h :
    (PredecessorRadii.reps n).card^2 ≤ 3*(PredecessorRadii.radii (PredecessorRadii.prev n)).card)) hf

theorem bad_mass :
    ∀ᶠ x : ℕ in atTop, ∀ n ∈ misses x,
      ((PredecessorRadii.reps n).card:ℝ) * Real.log (x:ℝ)^2 ≤ (BulkCircle.length x:ℝ)/576 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp fail_mass
  filter_upwards [eventually_ge_atTop (max N 100)] with x hx
  intro n hn
  obtain ⟨hT,hf⟩ := mem_filter.mp hn
  have hh := (mem_filter.mp hT).2
  have hx₁ : 100 ≤ x := by omega
  have hx₂ : x ≤ n := by omega
  have hx₃ : n ≤ 2*x := by omega
  have hl : Real.log (x:ℝ) ≤ Real.log ((2*n:ℕ):ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x))
      (by exact_mod_cast (by omega : x ≤ 2*n))
  have hc : n ≤ 128*BulkCircle.length x := by unfold BulkCircle.length; omega
  have hr : (n:ℝ) ≤ 128*(BulkCircle.length x:ℝ) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))) hl 2)
    (Nat.cast_nonneg _)).trans ((hN n (by omega) hf).trans ?_)
  linarith [Nat.cast_nonneg (BulkCircle.length x) (α:=ℝ)]

private noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

private lemma phase_add (u v : ℝ) : E (u + v) = E u * E v := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [E]
  let c : ℂ := (m : ℂ) * (2 * Real.pi * Complex.I)
  have he (t : ℝ) : E ((m : ℝ) * t) = Complex.exp (c * (t : ℂ)) := by
    unfold E c
    congr 1
    push_cast
    ring
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (by exact_mod_cast hm)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero)
  simp_rw [he]
  rw [integral_exp_mul_complex hc]
  simp [hm, c, Complex.exp_int_mul_two_pi_mul_I]


theorem full_bound {x L D n : ℕ} (hux : L+D+1≤x) :
    (∫ t in (0:ℝ)..1, integrand L D n t).re ≤
      ((PredecessorRadii.reps n).card:ℝ) * (Real.log x)^2 := by
  let w := ww L D
  unfold integrand
  simp_rw [as_mask _ _ _ hux]
  let I := Finset.range (x+1)
  let term := fun (k j : ℕ) (t : ℝ) =>
    ((w k : ℂ) * (w j : ℂ)) * E (((((k : ℤ) + j - n) : ℤ) : ℝ) * t)
  have hcont (k j : ℕ) : Continuous (term k j) := by dsimp [term, E]; fun_prop
  have hpoint (t : ℝ) : (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t)) ^ 2 * E (-(n : ℝ) * t) =
      ∑ k ∈ I, ∑ j ∈ I, term k j t := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun j _ => ?_))
    dsimp [term]
    push_cast
    rw [show ((k : ℝ) + j - n) * t = ((k : ℝ) * t + j * t) + -(n : ℝ) * t by ring,
      phase_add, phase_add]
    ring
  change (∫ t in (0:ℝ)..1, (∑ k ∈ I, (w k : ℂ) * E ((k : ℝ) * t))^2 * E (-(n:ℝ)*t)).re ≤ _
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum (fun k _ =>
    (continuous_finsetSum I (fun j _ => hcont k j)).intervalIntegrable _ _)]
  rw [Complex.re_sum]
  let cap (k : ℕ) := if k ∈ PredecessorRadii.reps n then (Real.log x)^2 else 0
  have cap_nn (k : ℕ) : 0 ≤ cap k := by unfold cap; split <;> positivity
  calc
    _ ≤ ∑ k ∈ I, cap k := by
      apply sum_le_sum
      intro k hk
      rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont k j).intervalIntegrable _ _),
        Complex.re_sum]
      calc
        _ ≤ ∑ j ∈ I, if k+j=n then cap k else 0 := by
          apply sum_le_sum
          intro j hj
          simp only [term, intervalIntegral.integral_const_mul,fourier_mode]
          by_cases he : k+j=n
          · rw [if_pos he, if_pos (show (k:ℤ)+j-n=0 by omega), mul_one,
              ← Complex.ofReal_mul,Complex.ofReal_re]
            by_cases hk₁ : L<k ∧ k≤L+D+1
            · by_cases hj₁ : L<j ∧ j≤L+D+1
              · rw [show w k=primeWeight k by simp [w,ww,hk₁],
                  show w j=primeWeight j by simp [w,ww,hj₁]]
                by_cases hpk : k.Prime
                · by_cases hpj : j.Prime
                  · have hr : k ∈ PredecessorRadii.reps n := by
                      apply mem_filter.mpr
                      exact ⟨mem_Icc.mpr ⟨hpk.one_le,by omega⟩, hpk, by rwa [show n-k=j by omega]⟩
                    have hkx : (k:ℝ) ≤ x := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
                    have hjx : (j:ℝ) ≤ x := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
                    simp only [cap,if_pos hr,primeWeight,if_pos hpk,if_pos hpj,sq]
                    exact mul_le_mul (Real.log_le_log (by exact_mod_cast hpk.pos) hkx)
                      (Real.log_le_log (by exact_mod_cast hpj.pos) hjx)
                      (Real.log_nonneg (by exact_mod_cast hpj.one_le))
                      (Real.log_nonneg (le_trans (by exact_mod_cast hpj.one_le) hjx))
                  · simpa [primeWeight,hpj] using cap_nn k
                · simpa [primeWeight,hpk] using cap_nn k
              · simpa [w,ww,hj₁] using cap_nn k
            · simpa [w,ww,hk₁] using cap_nn k
          · have he' : (k:ℤ)+j-n≠0 := by omega
            simp [he',he]
        _ ≤ cap k := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          have hc : (I.filter fun j => k+j=n).card ≤ 1 := by
            apply card_le_one.mpr
            intro i hi j hj
            have hi' := (mem_filter.mp hi).2
            have hj' := (mem_filter.mp hj).2
            omega
          exact mul_le_of_le_one_left (cap_nn k) (by exact_mod_cast hc)
    _ ≤ _ := by
      unfold cap
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (fun _ hx => (mem_filter.mp hx).2))) (sq_nonneg _)

theorem masked_failures {x L D M H : ℕ} {T : ℝ} {A : Set ℝ}
    (hux : L+D+1≤x)
    (hmiss : ∀ n ∈ misses x,
      ((PredecessorRadii.reps n).card:ℝ) * (Real.log x)^2 ≤ (D:ℝ)/576)
    (hA : MeasurableSet A) (hT : 0≤T)
    (hmajor : ∀ n∈(Ico (M-H) M) ∩ misses x, (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re)
    (hminor : ∀ t∈Set.Icc (0:ℝ) 1, t∉A → ‖S L D t‖ ≤ T) :
    (((Ico (M-H) M) ∩ misses x).card:ℝ)*((D:ℝ)/576)^2 ≤ T^2 * (((x:ℝ)+1)*(Real.log x)^2) := by
  let Tset := (Ico (M-H) M) ∩ misses x
  let minor (n : ℕ) := ∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t
  have hsub : Tset ⊆ range M := fun n hn => mem_range.mpr (mem_Ico.mp (mem_inter.mp hn).1).2
  have hf (n : ℕ) (hn : n∈Tset) : ((D:ℝ)/576)^2 ≤ ‖minor n‖^2 := by
    have hcap := (full_bound (n:=n) hux).trans (hmiss n (mem_inter.mp hn).2)
    have hcont : Continuous (integrand L D n) := by unfold integrand S primeSum phase; fun_prop
    have hsplit := WindowBessel.ExceptionalCoefficients.indicator_integral_split hA
      (hcont.intervalIntegrable 0 1)
    have hRe := congrArg Complex.re hsplit
    rw [Complex.add_re] at hRe
    change _ + (minor n).re = _ at hRe
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hcap, hmajor n hn, hRe, (abs_le.mp (Complex.abs_re_le_norm (minor n))).1]
  have hmoment : (∑ n ∈ range M, ‖minor n‖^2) ≤ T^2 * ∑ k ∈ range (x+1), (ww L D k)^2 := by
    unfold minor integrand
    simp_rw [as_mask _ _ _ hux] at hminor ⊢
    exact WindowBessel.minorFourthMoment x M (ww L D) A T hA hT hminor
  calc
    _ = ∑ _n ∈ Tset, ((D:ℝ)/576)^2 := by simp [Tset]
    _ ≤ ∑ n ∈ Tset, ‖minor n‖^2 := sum_le_sum hf
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
      (hmoment.trans (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg _)))

theorem misses_card_le (x : ℕ) : (misses x).card ≤ 2*x+1 := by
  calc (misses x).card ≤ (target x).card := card_le_card (filter_subset _ _)
    _ ≤ (range (2*x+1)).card := card_le_card (filter_subset _ _)
    _ = 2*x+1 := card_range _

theorem spectral_geometry {e x M : ℕ} (hx : 100≤x) (hsmall : 100*block e x≤x)
    (hJ : ((Ico (M-block e x) M) ∩ misses x).Nonempty) :
    0<start x M ∧ start x M+length x+1≤x ∧ x≤4*start x M ∧
    (∀ k : ℕ, start x M<k → k ≤ start x M+length x+1 → k∈band x) ∧
    ∀ n∈(Ico (M-block e x) M) ∩ misses x, ∃ m : ℕ, n=m+2*(start x M+1) ∧
      m≤length x ∧ length x-m≤block e x+1 := by
  obtain ⟨v,hv⟩ := hJ
  obtain ⟨hi,hh⟩ := mem_inter.mp hv
  have hvI := mem_Ico.mp hi
  have hvT := mem_filter.mp (mem_filter.mp hh).1
  dsimp [start,length] at *
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · intro k h1 h2
    simp only [band,mem_filter,mem_range]; omega
  · intro n hn
    have hIn := mem_Ico.mp (mem_inter.mp hn).1
    refine ⟨n-2*((M-x/32+1)/2-1+1),?_,?_,?_⟩ <;> omega

private theorem count_algebra (e : ℕ) (x d l c y : ℝ) (hx : 1≤x) (hl : 0<l)
    (hy : 0≤y) (hd : x≤64*d)
    (h : y*(d/576)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2)) :
    y ≤ (2*36864^2*c^2)*x/l^(2*e+18) := by
  have hx0 : 0<x := by linarith
  have hd' : 0≤d := by linarith
  have hp : y*(x/36864)^2 ≤ (c*x/l^(e+10))^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith : x/36864 ≤ d/576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1≤2*x) (by positivity : 0 ≤ (36864:ℝ)^2*c^2)
  have hL : (l^(e+10))^2 = l^(2*e+18)*l^2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  field_simp at hp
  rw [hL] at hp
  have hpos : (0:ℝ) < l^2 := by positivity
  have h6 : y*l^(2*e+18) ≤ 36864^2*c^2*(x+1) := by
    have h5 : y*l^(2*e+18)*l^2 ≤ 36864^2*c^2*(x+1)*l^2 := by
      calc y*l^(2*e+18)*l^2 = y*(l^(2*e+18)*l^2) := by ring
        _ ≤ 36864^2*c^2*(x+1)*l^2 := hp
    exact le_of_mul_le_mul_right h5 hpos
  linarith only [h6, hmax]

def spectralC (e : ℕ) : ℝ := 2*36864^2*((2:ℝ)^(e+11))^2

theorem spectral_block (e : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
      ((((Ico (M-block e x) M) ∩ misses x).card:ℝ)) ≤ spectralC e*x/(Real.log x)^(2*e+18) := by
  filter_upwards [eventually_grid e, eventually_major (2*e+36) (by omega), minor_window e,
    eventually_ge_atTop (100:ℕ), bad_mass] with x hgrid hmaj hmin hx100 hmiss
  intro M
  let T := (Ico (M-block e x) M) ∩ misses x
  by_cases hT : T.Nonempty
  · obtain ⟨hH,hHx,hsmall,hnum,hxD,hsep,hshort⟩ := grid_bounds e x hgrid
    let L := start x M
    let D := length x
    let Q := cut e x
    obtain ⟨hl,hux,hxL,_win,freq⟩ := spectral_geometry hx100 hsmall hT
    have hD : 0<D := by omega
    have hDL : D≤L := by dsimp [D,length,L] at *; omega
    have hxR : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    let A := GoldbachBlockGeometry.arcs Q D
    have hmajor (n : ℕ) (hn : n∈T) :
        (D:ℝ)/288 ≤ (∫ t in (0:ℝ)..1, A.indicator (integrand L D n) t).re := by
      obtain ⟨m,heq,hmd,hdm⟩ := freq n hn
      have he := (mem_filter.mp (mem_filter.mp (mem_inter.mp hn).2).1).2.1
      have hmd' : (D:ℝ) ≤ (block e x:ℝ)+1+m := by
        exact_mod_cast (show D ≤ block e x+1+m by omega)
      apply hmaj L D n m hxD hl hux heq he hmd hsep
      exact (mul_le_mul_of_nonneg_left (by linarith only [hmd'] : (D:ℝ)-m≤block e x+1) (by positivity)).trans hshort
    have hm := masked_failures (A:=A) hux hmiss (GoldbachEstermann.measurable_block_arcs _ _)
      (by positivity : 0≤(2:ℝ)^(e+11)*x/(Real.log x)^(e+10)) hmajor (hmin L D hxL hD hDL hux)
    exact count_algebra e x D _ _ _ hxR hlog (Nat.cast_nonneg _) (by exact_mod_cast hxD) hm
  · have he := Finset.not_nonempty_iff_eq_empty.mp hT
    change (T.card:ℝ) ≤ _
    rw [he]; simp only [card_empty,Nat.cast_zero]
    have hlog : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
    refine div_nonneg (mul_nonneg (by unfold spectralC; positivity) (Nat.cast_nonneg _)) ?_
    exact pow_nonneg hlog.le _

theorem spectral_band_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop,
    ((misses x).card : ℝ) * (Real.log x)^e ≤ C * x := by
  refine ⟨3000000*4^(e+18)*spectralC e, by unfold spectralC; positivity, ?_⟩
  filter_upwards [spectral_block e, eventually_grid e, eventually_ge_atTop (100:ℕ)] with x hm hg hx100
  obtain ⟨hH,hHx,_,hnum,_,_,_⟩ := grid_bounds e x hg
  have hI : (Ico x (2*x)).filter (fun n => n∈misses x) = misses x := by
    ext n
    constructor
    · intro hn; exact (mem_filter.mp hn).2
    · intro hn; have hg := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,hn⟩
  have short (M : ℕ) : (Ico (M-block e x) M).filter (fun n => n∈misses x) = (Ico (M-block e x) M) ∩ misses x := by
    ext n; simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n∈misses x) hH hHx
    (spectralC e*x/(Real.log x)^(2*e+18)) (fun M _ _ => by rw [short]; exact hm M)
  rw [hI] at bound
  have hlog : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hfactor : ((x/block e x+1:ℕ):ℝ) ≤ (3000000*4^(e+18))*(Real.log x)^(e+18) := by
    have hnum' : ((x/block e x+1:ℕ):ℝ) ≤ 3000000*(root e x:ℝ) := by exact_mod_cast hnum
    have hc := Polylog.cutoff_le_log (e+18) (by omega : 2≤x)
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc, hnum']
  have hsplit : (Real.log x)^(2*e+18) = (Real.log x)^e * (Real.log x)^(e+18) := by
    rw [← pow_add]; congr 1; ring
  have key : ((misses x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18) ≤
      (3000000*4^(e+18)*spectralC e) * x * (Real.log x)^(e+18) := by
    calc ((misses x).card:ℝ) * (Real.log x)^e * (Real.log x)^(e+18)
        = ((misses x).card:ℝ) * (Real.log x)^(2*e+18) := by rw [hsplit]; ring
      _ ≤ (((x/block e x+1:ℕ):ℝ) * (spectralC e*x/(Real.log x)^(2*e+18))) * (Real.log x)^(2*e+18) :=
          mul_le_mul_of_nonneg_right bound (pow_nonneg hlog.le _)
      _ = ((x/block e x+1:ℕ):ℝ) * (spectralC e*x) := by
          have hne : (Real.log x)^(2*e+18) ≠ 0 := pow_ne_zero _ (ne_of_gt hlog)
          field_simp <;> ring
      _ ≤ ((3000000*4^(e+18))*(Real.log x)^(e+18)) * (spectralC e * x) := by
          exact mul_le_mul_of_nonneg_right hfactor (by unfold spectralC; positivity)
      _ = (3000000*4^(e+18)*spectralC e) * x * (Real.log x)^(e+18) := by ring
  have hpos : (0:ℝ) < (Real.log x)^(e+18) := pow_pos hlog _
  exact le_of_mul_le_mul_right key hpos

open Cover

def exceptions (X : ℕ) := (range (X+1)).filter fun n => 4 ≤ n ∧ Even n ∧ fails n

theorem exceptions_subset (X T : ℕ) (hT : 200 ≤ T) :
    exceptions X ⊆ (exceptions X ∩ range (2*T+1)) ∪ (range (KT X T hT + 1)).biUnion (fun j => misses (xseq X j)) := by
  intro n hn
  have hn' := mem_filter.mp hn
  have hnX : n < X + 1 := mem_range.mp hn'.1
  have hev : Even n := hn'.2.2.1
  have hrep : fails n := hn'.2.2.2
  by_cases h : 13 * xseq X (KT X T hT) ≤ 12 * n
  · refine mem_union.mpr (Or.inr ?_)
    obtain ⟨j, hj, hmem⟩ := cover X T n hT hev (by omega) h
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), mem_filter.mpr ⟨hmem,hrep⟩⟩
  · refine mem_union.mpr (Or.inl ?_)
    refine mem_inter.mpr ⟨hn, mem_range.mpr ?_⟩
    have hK := KT_spec X T hT
    omega

theorem exceptions_card_le (X T : ℕ) (hT : 200 ≤ T) :
    ((exceptions X).card:ℝ) ≤ ((2*T+1:ℕ):ℝ) + ∑ j ∈ range (KT X T hT + 1), ((misses (xseq X j)).card:ℝ) := by
  have hsub := exceptions_subset X T hT
  have h1 : (exceptions X).card ≤ (exceptions X ∩ range (2*T+1)).card +
      ((range (KT X T hT+1)).biUnion (fun j => misses (xseq X j))).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have h2 : (exceptions X ∩ range (2*T+1)).card ≤ 2*T+1 :=
    (card_le_card (fun a ha => (mem_inter.mp ha).2)).trans (by rw [card_range])
  have h3 : ((range (KT X T hT+1)).biUnion (fun j => misses (xseq X j))).card ≤
      ∑ j ∈ range (KT X T hT+1), (misses (xseq X j)).card := card_biUnion_le
  have h4 := h1.trans (add_le_add h2 h3)
  exact_mod_cast h4

set_option maxHeartbeats 1600000 in
theorem exceptions_polylog (A : ℝ) (hA : 0 < A) : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    ((exceptions X).card:ℝ) ≤ ((X:ℕ):ℝ) * (Real.log ((X:ℕ):ℝ))^(-A) := by
  set e := ⌈A⌉₊ + 2 with he
  obtain ⟨C, hC, hband⟩ := spectral_band_bound e
  obtain ⟨N, hN⟩ := eventually_atTop.mp hband
  have heA : A ≤ (e:ℝ) := by
    have h1 := Nat.le_ceil A
    have h2 : ((⌈A⌉₊:ℕ):ℝ) ≤ (e:ℝ) := by rw [he]; exact_mod_cast Nat.le_add_right _ 2
    linarith
  have hAe : A - (e:ℝ) ≤ -2 := by
    have h1 := Nat.le_ceil A
    have h2 : (e:ℝ) = ((⌈A⌉₊:ℕ):ℝ) + 2 := by rw [he]; push_cast; ring
    linarith
  have htend4 : Tendsto (fun X : ℕ => ((X:ℕ):ℝ)^((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (1:ℝ)/4)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hF1 : ∀ᶠ X : ℕ in atTop, (N:ℝ)+1 ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := htend4.eventually_ge_atTop _
  have hF2 : ∀ᶠ X : ℕ in atTop, (201:ℝ) ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := htend4.eventually_ge_atTop _
  have hF3 : ∀ᶠ X : ℕ in atTop, max (20*Real.log 2 + 1) 20 ≤ Real.log ((X:ℕ):ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
  have hF4 : ∀ᶠ X : ℕ in atTop, (Real.log ((X:ℕ):ℝ))^A ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := by
    have h := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0:ℝ) < (1:ℝ)/4)).tendsto_div_nhds_zero
    have h2 := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h3 := h2.eventually_lt_const zero_lt_one
    simp only [Function.comp_def] at h3
    filter_upwards [h3, eventually_ge_atTop (2:ℕ)] with X hX hX2
    have hxpos : (0:ℝ) < ((X:ℕ):ℝ) := by exact_mod_cast (show 0<X by omega)
    have hq : (0:ℝ) < ((X:ℕ):ℝ)^((1:ℝ)/4) := Real.rpow_pos_of_pos hxpos _
    rw [div_lt_one hq] at hX
    exact le_of_lt hX
  have hF5 : ∀ᶠ X : ℕ in atTop, (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) ≤ 1/(30*C*5^e) := by
    have hb : (0:ℝ) < 1/(30*C*5^e) := by positivity
    have h : Tendsto (fun X : ℕ => (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => (Real.log x)^((A:ℝ)-(e:ℝ))) atTop (𝓝 0) := by
        have h4 : (A:ℝ)-(e:ℝ) = -((e:ℝ)-A) := by ring
        rw [h4]
        exact (tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < (e:ℝ)-A)).comp Real.tendsto_log_atTop
      exact h1.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [h.eventually (Iio_mem_nhds hb)] with X hX
    exact le_of_lt hX
  have hF6 : ∀ᶠ X : ℕ in atTop, 12*5^e ≤ ((X:ℕ):ℝ)^((1:ℝ)/2) := by
    have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((12*5^e)^2)
    filter_upwards [h] with X hX
    have h5e : (0:ℝ) ≤ 12*5^e := by positivity
    have h1 : Real.sqrt ((12*5^e)^2) ≤ Real.sqrt ((X:ℕ):ℝ) := Real.sqrt_le_sqrt hX
    rw [Real.sqrt_sq h5e, Real.sqrt_eq_rpow] at h1
    exact h1
  have hmain : ∀ᶠ X : ℕ in atTop, ((exceptions X).card:ℝ) ≤ ((X:ℕ):ℝ) * (Real.log ((X:ℕ):ℝ))^(-A) := by
    filter_upwards [hF1, hF2, hF3, hF4, hF5, hF6, eventually_ge_atTop (1:ℕ)] with X hN1 h201 hlogX hlA h5 hsq hX1
    have hxpos : (0:ℝ) < ((X:ℕ):ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hx1 : (1:ℝ) ≤ ((X:ℕ):ℝ) := by exact_mod_cast hX1
    have hq : (0:ℝ) < ((X:ℕ):ℝ)^((1:ℝ)/4) := Real.rpow_pos_of_pos hxpos _
    have hthrlt : ((X:ℕ):ℝ)^((1:ℝ)/4) < ((thr X:ℕ):ℝ) + 1 := Nat.lt_floor_add_one _
    have hthrge : (200:ℝ) ≤ ((thr X:ℕ):ℝ) := by linarith
    have hT200 : 200 ≤ thr X := by
      have h : (200:ℕ) ≤ thr X := by exact_mod_cast hthrge
      exact h
    have hNle : N ≤ thr X := by
      have h : (N:ℕ) < thr X := by
        have : (N:ℝ) < ((thr X:ℕ):ℝ) := by linarith
        exact_mod_cast this
      omega
    have hthr1 : 1 ≤ thr X := by omega
    have hthrR1 : (1:ℝ) ≤ ((thr X:ℕ):ℝ) := by exact_mod_cast hthr1
    have hthrR0 : (0:ℝ) < ((thr X:ℕ):ℝ) := by linarith
    have hthrle : ((thr X:ℕ):ℝ) ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hthrX : thr X ≤ X := by
      have h2 : ((X:ℕ):ℝ)^((1:ℝ)/4) ≤ ((X:ℕ):ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1:ℝ)/4 ≤ 1)
        simpa using this
      exact_mod_cast (hthrle.trans h2)
    have hl20 : (20:ℝ) ≤ Real.log ((X:ℕ):ℝ) := le_trans (le_max_right _ _) hlogX
    have hlbig : 20*Real.log 2 + 1 ≤ Real.log ((X:ℕ):ℝ) := le_trans (le_max_left _ _) hlogX
    have hlpos : (0:ℝ) < Real.log ((X:ℕ):ℝ) := by linarith
    have hl1 : (1:ℝ) ≤ Real.log ((X:ℕ):ℝ) := by linarith
    have hlogT : (1/5) * Real.log ((X:ℕ):ℝ) ≤ Real.log ((thr X:ℕ):ℝ) := by
      have hhalf : ((X:ℕ):ℝ)^((1:ℝ)/4)/2 < ((thr X:ℕ):ℝ) := by linarith
      have h1 : Real.log (((X:ℕ):ℝ)^((1:ℝ)/4)/2) ≤ Real.log ((thr X:ℕ):ℝ) :=
        Real.log_le_log (by positivity) (le_of_lt hhalf)
      have h2 : Real.log (((X:ℕ):ℝ)^((1:ℝ)/4)/2) = (1/4)*Real.log ((X:ℕ):ℝ) - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hxpos]
      rw [h2] at h1
      linarith
    have hlT1 : (1:ℝ) ≤ Real.log ((thr X:ℕ):ℝ) := by linarith
    have hlT0 : (0:ℝ) ≤ Real.log ((thr X:ℕ):ℝ) := le_trans (by norm_num) hlT1
    have hLl : (Real.log ((thr X:ℕ):ℝ))^e ≤ (Real.log ((X:ℕ):ℝ))^e := by
      apply pow_le_pow_left₀ hlT0 ?_ e
      exact Real.log_le_log hthrR0 (by exact_mod_cast hthrX)
    have hLe : (Real.log ((X:ℕ):ℝ))^e ≤ 5^e * (Real.log ((thr X:ℕ):ℝ))^e := by
      have h1 : Real.log ((X:ℕ):ℝ)/5 ≤ Real.log ((thr X:ℕ):ℝ) := by linarith
      have h2 : (Real.log ((X:ℕ):ℝ)/5)^e ≤ (Real.log ((thr X:ℕ):ℝ))^e :=
        pow_le_pow_left₀ (by positivity) h1 e
      have h3 : (Real.log ((X:ℕ):ℝ)/5)^e = (Real.log ((X:ℕ):ℝ))^e/5^e := by rw [div_pow]
      have h4 : (0:ℝ) < 5^e := by positivity
      rw [h3, div_le_iff₀ h4] at h2
      calc (Real.log ((X:ℕ):ℝ))^e ≤ (Real.log ((thr X:ℕ):ℝ))^e * 5^e := h2
        _ = 5^e * (Real.log ((thr X:ℕ):ℝ))^e := by ring
    have hgeo : ∑ j ∈ range (KT X (thr X) hT200), ((xseq X j:ℕ):ℝ) ≤ 15 * ((X:ℕ):ℝ) := by
      have h := geo_sum_range (r := (14:ℝ)/15) (by norm_num) (by norm_num)
        (fun j => ((xseq X j:ℕ):ℝ)) (fun j => Nat.cast_nonneg _) 0 (KT X (thr X) hT200)
        (fun j hj1 hj2 => by
          have hjK : j < KT X (thr X) hT200 := by omega
          exact xseq_ratio X j (by have := KT_min X (thr X) hT200 hjK; omega))
      have h2 : (1:ℝ) - 14/15 = 1/15 := by norm_num
      rw [h2] at h
      simp only [Nat.zero_add, xseq_zero] at h
      linarith
    have hsum1 : (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ)) *
        (Real.log ((thr X:ℕ):ℝ))^e ≤ 15*C*((X:ℕ):ℝ) := by
      have h1 : ∀ j ∈ range (KT X (thr X) hT200),
          ((misses (xseq X j)).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e ≤ C * ((xseq X j:ℕ):ℝ) := by
        intro j hj
        have hjK : j < KT X (thr X) hT200 := mem_range.mp hj
        have hxj : thr X ≤ xseq X j := KT_min X (thr X) hT200 hjK
        have hNle' : N ≤ xseq X j := le_trans hNle hxj
        have hlogmono : Real.log ((thr X:ℕ):ℝ) ≤ Real.log ((xseq X j:ℕ):ℝ) :=
          Real.log_le_log hthrR0 (by exact_mod_cast hxj)
        have hband1 := hN (xseq X j) hNle'
        calc ((misses (xseq X j)).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e
            ≤ ((misses (xseq X j)).card:ℝ) * (Real.log ((xseq X j:ℕ):ℝ))^e := by
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlT0 hlogmono e) (Nat.cast_nonneg _)
          _ ≤ C * ((xseq X j:ℕ):ℝ) := hband1
      calc (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e
          = ∑ j ∈ range (KT X (thr X) hT200), (((misses (xseq X j)).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e) := by
            rw [Finset.sum_mul]
        _ ≤ ∑ j ∈ range (KT X (thr X) hT200), (C * ((xseq X j:ℕ):ℝ)) := Finset.sum_le_sum h1
        _ = C * ∑ j ∈ range (KT X (thr X) hT200), ((xseq X j:ℕ):ℝ) := by rw [Finset.mul_sum]
        _ ≤ C * (15*((X:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hgeo hC.le
        _ = 15*C*((X:ℕ):ℝ) := by ring
    have hlast : ((misses (xseq X (KT X (thr X) hT200))).card:ℝ) ≤ 3 * ((thr X:ℕ):ℝ) := by
      have h1 := misses_card_le (xseq X (KT X (thr X) hT200))
      have h2 := KT_spec X (thr X) hT200
      have hc1 : ((misses (xseq X (KT X (thr X) hT200))).card:ℝ) ≤
          2*((xseq X (KT X (thr X) hT200):ℕ):ℝ)+1 := by exact_mod_cast h1
      have hc2 : ((xseq X (KT X (thr X) hT200):ℕ):ℝ) + 1 ≤ ((thr X:ℕ):ℝ) := by
        exact_mod_cast (show xseq X (KT X (thr X) hT200) + 1 ≤ thr X by omega)
      linarith
    have hEc : ((exceptions X).card:ℝ) ≤ ((2*(thr X)+1:ℕ):ℝ) +
        ∑ j ∈ range (KT X (thr X) hT200 + 1), ((misses (xseq X j)).card:ℝ) := exceptions_card_le X (thr X) hT200
    have hsplit : ∑ j ∈ range (KT X (thr X) hT200 + 1), ((misses (xseq X j)).card:ℝ) =
        (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ)) +
        ((misses (xseq X (KT X (thr X) hT200))).card:ℝ) := by rw [sum_range_succ]
    have hEc2 : ((exceptions X).card:ℝ) ≤ ((2*(thr X)+1:ℕ):ℝ) +
        (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ)) +
        ((misses (xseq X (KT X (thr X) hT200))).card:ℝ) := by
      rw [hsplit] at hEc; linarith
    have hposL : (0:ℝ) ≤ (Real.log ((thr X:ℕ):ℝ))^e := pow_nonneg hlT0 _
    have hE : ((exceptions X).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e ≤
        (5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ) := by
      calc ((exceptions X).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e
          ≤ (((2*(thr X)+1:ℕ):ℝ) + (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ)) +
              ((misses (xseq X (KT X (thr X) hT200))).card:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e :=
            mul_le_mul_of_nonneg_right hEc2 hposL
        _ = ((2*(thr X)+1:ℕ):ℝ)*(Real.log ((thr X:ℕ):ℝ))^e +
              (∑ j ∈ range (KT X (thr X) hT200), ((misses (xseq X j)).card:ℝ))*(Real.log ((thr X:ℕ):ℝ))^e +
              ((misses (xseq X (KT X (thr X) hT200))).card:ℝ)*(Real.log ((thr X:ℕ):ℝ))^e := by ring
        _ ≤ ((2*(thr X)+1:ℕ):ℝ)*(Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ) +
              3*((thr X:ℕ):ℝ)*(Real.log ((thr X:ℕ):ℝ))^e := by
            have hh := add_le_add hsum1 (mul_le_mul_of_nonneg_right hlast hposL)
            linarith
        _ = (5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ) := by
            have hcast : ((2*(thr X)+1:ℕ):ℝ) = 2*((thr X:ℕ):ℝ) + 1 := by push_cast; ring
            rw [hcast]; ring
    have hLe' : (Real.log ((X:ℕ):ℝ))^(e:ℝ) ≤ 5^e * (Real.log ((thr X:ℕ):ℝ))^e := by
      rw [Real.rpow_natCast]; exact hLe
    have hrpow : (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((X:ℕ):ℝ))^(e:ℝ) =
        (Real.log ((X:ℕ):ℝ))^A := by
      rw [← Real.rpow_add hlpos]
      congr 1
      ring
    have hrn : (0:ℝ) ≤ (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) := Real.rpow_nonneg hlpos.le _
    have hre : (0:ℝ) ≤ (Real.log ((X:ℕ):ℝ))^(e:ℝ) := Real.rpow_nonneg hlpos.le _
    have h5e0 : (0:ℝ) ≤ 5^e := by positivity
    have step1 : ((exceptions X).card:ℝ) * (Real.log ((X:ℕ):ℝ))^A ≤
        5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (((exceptions X).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e) := by
      calc ((exceptions X).card:ℝ) * (Real.log ((X:ℕ):ℝ))^A
          = ((exceptions X).card:ℝ) * ((Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((X:ℕ):ℝ))^(e:ℝ)) := by
            rw [hrpow]
        _ ≤ ((exceptions X).card:ℝ) * ((Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
              (5^e * (Real.log ((thr X:ℕ):ℝ))^e)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left hLe' hrn
        _ = 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (((exceptions X).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e) := by ring
    have hcoef : (0:ℝ) ≤ 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) := mul_nonneg h5e0 hrn
    have step2 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (((exceptions X).card:ℝ) * (Real.log ((thr X:ℕ):ℝ))^e) ≤
        5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
          ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ)) :=
      mul_le_mul_of_nonneg_left hE hcoef
    have t2 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (15*C*((X:ℕ):ℝ)) ≤ ((X:ℕ):ℝ)/2 := by
      have h2 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (15*C*((X:ℕ):ℝ)) ≤
          5^e * (1/(30*C*5^e)) * (15*C*((X:ℕ):ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left h5 h5e0
      refine h2.trans (le_of_eq ?_)
      have hC0 : C ≠ 0 := ne_of_gt hC
      have h5ne : (5:ℝ)^e ≠ 0 := by positivity
      field_simp <;> ring
    have t1 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
        ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e) ≤ ((X:ℕ):ℝ)/2 := by
      have h1 : (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e ≤
          (Real.log ((X:ℕ):ℝ))^A := by
        calc (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e
            ≤ (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((X:ℕ):ℝ))^e := by
              exact mul_le_mul_of_nonneg_left hLl hrn
          _ ≤ (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((X:ℕ):ℝ))^(e:ℝ) := by
              exact mul_le_mul_of_nonneg_left (by rw [Real.rpow_natCast]) hrn
          _ = (Real.log ((X:ℕ):ℝ))^A := hrpow
      have h2 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
          ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e) =
          5^e * (5*((thr X:ℕ):ℝ)+1) * ((Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e) := by ring
      have hx4 : (1:ℝ) ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := by
        have := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) hx1 (by norm_num : (0:ℝ) ≤ (1:ℝ)/4)
        simpa using this
      have ha : 5*((thr X:ℕ):ℝ)+1 ≤ 6*((X:ℕ):ℝ)^((1:ℝ)/4) := by linarith
      have hpos1 : (0:ℝ) ≤ 5^e * (6*((X:ℕ):ℝ)^((1:ℝ)/4)) := by positivity
      have hq2 : (0:ℝ) ≤ ((X:ℕ):ℝ)^((1:ℝ)/4) := le_of_lt hq
      rw [h2]
      calc 5^e * (5*((thr X:ℕ):ℝ)+1) * ((Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (Real.log ((thr X:ℕ):ℝ))^e)
          ≤ 5^e * (5*((thr X:ℕ):ℝ)+1) * (Real.log ((X:ℕ):ℝ))^A := by
            exact mul_le_mul_of_nonneg_left h1 (mul_nonneg h5e0 (by linarith))
        _ ≤ 5^e * (6*((X:ℕ):ℝ)^((1:ℝ)/4)) * (Real.log ((X:ℕ):ℝ))^A :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha h5e0) (Real.rpow_nonneg hlpos.le _)
        _ ≤ 5^e * (6*((X:ℕ):ℝ)^((1:ℝ)/4)) * ((X:ℕ):ℝ)^((1:ℝ)/4) :=
            mul_le_mul_of_nonneg_left hlA hpos1
        _ = 6*5^e*((X:ℕ):ℝ)^((1:ℝ)/2) := by
            have hh : ((X:ℕ):ℝ)^((1:ℝ)/4)*((X:ℕ):ℝ)^((1:ℝ)/4) = ((X:ℕ):ℝ)^((1:ℝ)/2) := by
              rw [← Real.rpow_add hxpos, show (1:ℝ)/4 + 1/4 = 1/2 by norm_num]
            rw [show 5^e * (6*((X:ℕ):ℝ)^((1:ℝ)/4)) * ((X:ℕ):ℝ)^((1:ℝ)/4)
                  = 6*5^e*(((X:ℕ):ℝ)^((1:ℝ)/4)*((X:ℕ):ℝ)^((1:ℝ)/4)) by ring, hh]
        _ ≤ ((X:ℕ):ℝ)/2 := by
            have hhalf : ((X:ℕ):ℝ)^((1:ℝ)/2)*((X:ℕ):ℝ)^((1:ℝ)/2) = ((X:ℕ):ℝ) := by
              rw [← Real.rpow_add hxpos, show (1:ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one]
            have hkey : 6*5^e*((X:ℕ):ℝ)^((1:ℝ)/2)*2 ≤ ((X:ℕ):ℝ) := by
              calc 6*5^e*((X:ℕ):ℝ)^((1:ℝ)/2)*2 = 12*5^e*((X:ℕ):ℝ)^((1:ℝ)/2) := by ring
                _ ≤ ((X:ℕ):ℝ)^((1:ℝ)/2)*((X:ℕ):ℝ)^((1:ℝ)/2) :=
                    mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hxpos.le _)
                _ = ((X:ℕ):ℝ) := hhalf
            linarith
    have step3 : 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
        ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ)) ≤ ((X:ℕ):ℝ) := by
      calc 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
          ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e + 15*C*((X:ℕ):ℝ))
          = 5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) *
              ((5*((thr X:ℕ):ℝ)+1) * (Real.log ((thr X:ℕ):ℝ))^e) +
            5^e * (Real.log ((X:ℕ):ℝ))^((A:ℝ)-(e:ℝ)) * (15*C*((X:ℕ):ℝ)) := by ring
        _ ≤ ((X:ℕ):ℝ)/2 + ((X:ℕ):ℝ)/2 := add_le_add t1 t2
        _ = ((X:ℕ):ℝ) := by ring
    have hfinal : ((exceptions X).card:ℝ) * (Real.log ((X:ℕ):ℝ))^A ≤ ((X:ℕ):ℝ) :=
      step1.trans (step2.trans step3)
    have hdiv : ((exceptions X).card:ℝ) ≤ ((X:ℕ):ℝ) / (Real.log ((X:ℕ):ℝ))^A :=
      (le_div_iff₀ (by positivity)).mpr hfinal
    have hrw : ((X:ℕ):ℝ) / (Real.log ((X:ℕ):ℝ))^A = ((X:ℕ):ℝ) * (Real.log ((X:ℕ):ℝ))^(-A) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hlpos.le]
    rw [hrw] at hdiv
    exact hdiv
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp hmain
  exact ⟨X₀, hX₀⟩

theorem exception_density_zero : Tendsto (fun X : ℕ => ((exceptions X).card:ℝ)/((X:ℕ):ℝ)) atTop (nhds 0) := by
  obtain ⟨X₀, hX₀⟩ := exceptions_polylog 1 (by norm_num)
  have hlog : Tendsto (fun X : ℕ => (Real.log ((X:ℕ):ℝ))^(-(1:ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards [eventually_ge_atTop X₀] with X hX
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (max X₀ 1)] with X hX
    have h1 : ((exceptions X).card:ℝ) ≤ ((X:ℕ):ℝ) * (Real.log ((X:ℕ):ℝ))^(-(1:ℝ)) :=
      hX₀ X (le_trans (le_max_left _ _) hX)
    have hxpos : (0:ℝ) < ((X:ℕ):ℝ) := by
      have : 1 ≤ X := le_trans (le_max_right _ _) hX
      exact_mod_cast (show 0 < X by omega)
    rw [div_le_iff₀ hxpos]
    calc ((exceptions X).card:ℝ) ≤ ((X:ℕ):ℝ) * (Real.log ((X:ℕ):ℝ))^(-(1:ℝ)) := h1
      _ = (Real.log ((X:ℕ):ℝ))^(-(1:ℝ)) * ((X:ℕ):ℝ) := by ring


end
end SpectrumDensity
