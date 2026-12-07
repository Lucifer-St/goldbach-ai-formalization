import Mathlib
import Main
import Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302

/- Locally checked modulus-19 subrange. Published analytical sources are attributed in the constituent declarations. -/
section
namespace LowHeightCert20
open Complex Real Finset DirichletAbelCore LowHeightCert16 LowHeightCertGamma1 Conjectures.Goldbach.GmUnsmoothPsiApAux

set_option maxHeartbeats 400000 in
lemma evalTermZ_spec_mid20 {k : ℕ} (hk1 : 1 ≤ k) (hk70 : k ≤ 70) {cr ci tZ : ℤ}
    {z : ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (hre : |(cr : ℝ) / SR - z.re| ≤ ε / SR) (him : |(ci : ℝ) / SR - z.im| ≤ ε / SR)
    (hcb : |cr| ≤ 2400000) (hcib : |ci| ≤ 2400000) (htZ : |tZ| ≤ 8 * S) :
    let p := evalTermZ k cr ci tZ
    let exact := (k : ℂ) ^ (-((1 / 2 : ℂ) + (((tZ : ℝ) / SR : ℝ) : ℂ) * Complex.I)) * z
    let wR : ℝ := ((invSqrtZ k : ℕ) : ℝ) / SR
    ‖((p.1 : ℝ) / SR + ((p.2 : ℝ) / SR) * Complex.I) - exact‖ ≤
      (12 + 2326 * wR + (4 * wR + 1) * ε) / SR := by
  intro p exact wR
  have hSpos : (0 : ℤ) < S := by decide
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  set t : ℝ := (tZ : ℝ) / SR
  have ht_abs : |t| ≤ 8 := by
    dsimp [t, SR]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000000)]
    have : |(tZ : ℝ)| ≤ 8000000 := by exact_mod_cast (by dsimp [S] at htZ; exact htZ : |tZ| ≤ 8000000)
    linarith
  let th := -((tZ * (logLo k : ℤ)).ediv S)
  have hlog_le : logLo k ≤ 4300000 := logLo_le_4300000 k (Finset.mem_Icc.mpr ⟨hk1, hk70⟩)
  have hth_abs : |th| ≤ 40 * S := by
    have htZ' : -8000000 ≤ tZ ∧ tZ ≤ 8000000 := by rw [abs_le] at htZ; dsimp [S] at htZ; exact htZ
    have hmul : -34400000000000 ≤ tZ * (logLo k : ℤ) ∧ tZ * (logLo k : ℤ) ≤ 34400000000000 := by
      have : (0 : ℤ) ≤ (logLo k : ℤ) ∧ (logLo k : ℤ) ≤ 4300000 := ⟨Nat.cast_nonneg _, by exact_mod_cast hlog_le⟩
      constructor <;> nlinarith
    have hd := abs_ediv_sub_div_le_one (tZ * (logLo k : ℤ)) hSpos
    have hdR : |((tZ * (logLo k : ℤ)).ediv S : ℝ)| ≤ 40000000 := by
      have h1 : |((tZ * (logLo k : ℤ) : ℤ) : ℝ) / (S : ℝ)| ≤ 34400000 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < (S : ℝ))]
        have hmulR : |((tZ * (logLo k : ℤ) : ℤ) : ℝ)| ≤ 34400000000000 := by
          rw [abs_le]; exact ⟨by exact_mod_cast hmul.1, by exact_mod_cast hmul.2⟩
        linarith
      rw [abs_le] at hd h1 ⊢; constructor <;> linarith
    have hdZ : |(tZ * (logLo k : ℤ)).ediv S| ≤ 40000000 := by exact_mod_cast hdR
    show |-((tZ * (logLo k : ℤ)).ediv S)| ≤ 40 * S
    rw [abs_neg]; exact hdZ.trans (by decide)
  have hth_err : |(th : ℝ) / SR - (-t * Real.log (k : ℝ))| ≤ 177 / SR := by
    have hd := abs_ediv_sub_div_le_one (tZ * (logLo k : ℤ)) hSpos
    have h1 : |((tZ * (logLo k : ℤ)).ediv S : ℝ) / SR - t * (((logLo k : ℕ) : ℝ) / SR)| ≤ 1 / SR := by
      have heq : ((tZ * (logLo k : ℤ)).ediv S : ℝ) / SR - t * (((logLo k : ℕ) : ℝ) / SR) =
          (((tZ * (logLo k : ℤ)).ediv S : ℝ) - ((tZ * (logLo k : ℤ) : ℤ) : ℝ) / (S : ℝ)) / SR := by
        dsimp [t, S, SR]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hSR0]
      exact div_le_div_of_nonneg_right hd hSR0.le
    have hlog := logLo_err_le_22 hk1 (by omega)
    have h2 : |t * (((logLo k : ℕ) : ℝ) / SR) - t * Real.log (k : ℝ)| ≤ 176 / SR := by
      rw [← mul_sub, abs_mul]
      calc |t| * |((logLo k : ℕ) : ℝ) / SR - Real.log (k : ℝ)| ≤ 8 * (22 / SR) :=
            mul_le_mul ht_abs hlog (abs_nonneg _) (by norm_num)
        _ = 176 / SR := by ring
    have hth_cast : (th : ℝ) = -((tZ * (logLo k : ℤ)).ediv S : ℝ) := by dsimp [th]; push_cast; rfl
    rw [hth_cast, neg_div]
    rw [show -(((tZ * (logLo k : ℤ)).ediv S : ℝ) / SR) - -t * Real.log (k : ℝ) =
        -((((tZ * (logLo k : ℤ)).ediv S : ℝ) / SR - t * (((logLo k : ℕ) : ℝ) / SR)) +
          (t * (((logLo k : ℕ) : ℝ) / SR) - t * Real.log (k : ℝ))) by ring, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨hcs1, hcs2⟩ := cosSinZ_spec_mid hth_abs
  set cR : ℝ := ((cosSinZ th).1 : ℝ) / SR
  set sR : ℝ := ((cosSinZ th).2 : ℝ) / SR
  set C : ℝ := Real.cos (-t * Real.log (k : ℝ))
  set Si : ℝ := Real.sin (-t * Real.log (k : ℝ))
  have hc_err : |cR - C| ≤ 242 / SR := by
    have hlip := (Real.abs_cos_sub_cos_le ((th : ℝ) / SR) (-t * Real.log (k : ℝ))).trans hth_err
    rw [abs_le] at hlip hcs1 ⊢; constructor <;> linarith
  have hs_err : |sR - Si| ≤ 242 / SR := by
    have hlip := (Real.abs_sin_sub_sin_le ((th : ℝ) / SR) (-t * Real.log (k : ℝ))).trans hth_err
    rw [abs_le] at hlip hcs2 ⊢; constructor <;> linarith
  have hC_le : |C| ≤ 1 := Real.abs_cos_le_one _
  have hSi_le : |Si| ≤ 1 := Real.abs_sin_le_one _
  have hcr_le : |(cr : ℝ) / SR| ≤ 12 / 5 := by
    rw [abs_div, abs_of_pos hSR0]
    have : |(cr : ℝ)| ≤ 2400000 := by exact_mod_cast hcb
    dsimp [SR]; linarith
  have hci_le : |(ci : ℝ) / SR| ≤ 12 / 5 := by
    rw [abs_div, abs_of_pos hSR0]
    have : |(ci : ℝ)| ≤ 2400000 := by exact_mod_cast hcib
    dsimp [SR]; linarith
  let pr := ((cosSinZ th).1 * cr - (cosSinZ th).2 * ci).ediv S
  let pi_ := ((cosSinZ th).1 * ci + (cosSinZ th).2 * cr).ediv S
  have hpr_err : |(pr : ℝ) / SR - (C * z.re - Si * z.im)| ≤ (1163 + 2 * ε) / SR := by
    have hd := abs_ediv_sub_div_le_one ((cosSinZ th).1 * cr - (cosSinZ th).2 * ci) hSpos
    have h1 : |(pr : ℝ) / SR - (cR * ((cr : ℝ) / SR) - sR * ((ci : ℝ) / SR))| ≤ 1 / SR := by
      have heq : (pr : ℝ) / SR - (cR * ((cr : ℝ) / SR) - sR * ((ci : ℝ) / SR)) =
          ((pr : ℝ) - (((cosSinZ th).1 * cr - (cosSinZ th).2 * ci : ℤ) : ℝ) / (S : ℝ)) / SR := by
        dsimp [cR, sR, S, SR]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right hd hSR0.le
    have h2 : |cR * ((cr : ℝ) / SR) - C * z.re| ≤ (580.8 + ε) / SR := by
      rw [show cR * ((cr : ℝ) / SR) - C * z.re =
          (cR - C) * ((cr : ℝ) / SR) + C * ((cr : ℝ) / SR - z.re) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |cR - C| * |(cr : ℝ) / SR| ≤ (242 / SR) * (12 / 5) :=
        mul_le_mul hc_err hcr_le (abs_nonneg _) (by norm_num [SR])
      have hb : |C| * |(cr : ℝ) / SR - z.re| ≤ 1 * (ε / SR) :=
        mul_le_mul hC_le hre (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |sR * ((ci : ℝ) / SR) - Si * z.im| ≤ (580.8 + ε) / SR := by
      rw [show sR * ((ci : ℝ) / SR) - Si * z.im =
          (sR - Si) * ((ci : ℝ) / SR) + Si * ((ci : ℝ) / SR - z.im) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |sR - Si| * |(ci : ℝ) / SR| ≤ (242 / SR) * (12 / 5) :=
        mul_le_mul hs_err hci_le (abs_nonneg _) (by norm_num [SR])
      have hb : |Si| * |(ci : ℝ) / SR - z.im| ≤ 1 * (ε / SR) :=
        mul_le_mul hSi_le him (abs_nonneg _) (by norm_num)
      linarith
    rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have hpi_err : |(pi_ : ℝ) / SR - (C * z.im + Si * z.re)| ≤ (1163 + 2 * ε) / SR := by
    have hd := abs_ediv_sub_div_le_one ((cosSinZ th).1 * ci + (cosSinZ th).2 * cr) hSpos
    have h1 : |(pi_ : ℝ) / SR - (cR * ((ci : ℝ) / SR) + sR * ((cr : ℝ) / SR))| ≤ 1 / SR := by
      have heq : (pi_ : ℝ) / SR - (cR * ((ci : ℝ) / SR) + sR * ((cr : ℝ) / SR)) =
          ((pi_ : ℝ) - (((cosSinZ th).1 * ci + (cosSinZ th).2 * cr : ℤ) : ℝ) / (S : ℝ)) / SR := by
        dsimp [cR, sR, S, SR]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right hd hSR0.le
    have h2 : |cR * ((ci : ℝ) / SR) - C * z.im| ≤ (580.8 + ε) / SR := by
      rw [show cR * ((ci : ℝ) / SR) - C * z.im =
          (cR - C) * ((ci : ℝ) / SR) + C * ((ci : ℝ) / SR - z.im) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |cR - C| * |(ci : ℝ) / SR| ≤ (242 / SR) * (12 / 5) :=
        mul_le_mul hc_err hci_le (abs_nonneg _) (by norm_num [SR])
      have hb : |C| * |(ci : ℝ) / SR - z.im| ≤ 1 * (ε / SR) :=
        mul_le_mul hC_le him (abs_nonneg _) (by norm_num)
      linarith
    have h3 : |sR * ((cr : ℝ) / SR) - Si * z.re| ≤ (580.8 + ε) / SR := by
      rw [show sR * ((cr : ℝ) / SR) - Si * z.re =
          (sR - Si) * ((cr : ℝ) / SR) + Si * ((cr : ℝ) / SR - z.re) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have ha : |sR - Si| * |(cr : ℝ) / SR| ≤ (242 / SR) * (12 / 5) :=
        mul_le_mul hs_err hcr_le (abs_nonneg _) (by norm_num [SR])
      have hb : |Si| * |(cr : ℝ) / SR - z.re| ≤ 1 * (ε / SR) :=
        mul_le_mul hSi_le hre (abs_nonneg _) (by norm_num)
      linarith
    rw [abs_le] at h1 h2 h3 ⊢; constructor <;> linarith
  have hw := invSqrtZ_spec hk1
  set invS : ℝ := 1 / Real.sqrt (k : ℝ)
  have hw_nn : 0 ≤ wR := by dsimp [wR]; positivity
  have hw_err : |wR - invS| ≤ 1 / SR := by
    have h2 : ((invSqrtZ k + 1 : ℕ) : ℝ) / SR = wR + 1 / SR := by dsimp only [wR]; push_cast; ring
    dsimp only [wR] at h2 ⊢
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hpr_abs : |C * z.re - Si * z.im| ≤ 5 + 2 * ε / SR := by
    have hzre : |z.re| ≤ 12 / 5 + ε / SR := by rw [abs_le] at hre hcr_le ⊢; constructor <;> linarith
    have hzim : |z.im| ≤ 12 / 5 + ε / SR := by rw [abs_le] at him hci_le ⊢; constructor <;> linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |C| * |z.re| ≤ 1 * (12 / 5 + ε / SR) := mul_le_mul hC_le hzre (abs_nonneg _) (by norm_num)
    have a2 : |Si| * |z.im| ≤ 1 * (12 / 5 + ε / SR) := mul_le_mul hSi_le hzim (abs_nonneg _) (by norm_num)
    linarith
  have hpi_abs : |C * z.im + Si * z.re| ≤ 5 + 2 * ε / SR := by
    have hzre : |z.re| ≤ 12 / 5 + ε / SR := by rw [abs_le] at hre hcr_le ⊢; constructor <;> linarith
    have hzim : |z.im| ≤ 12 / 5 + ε / SR := by rw [abs_le] at him hci_le ⊢; constructor <;> linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 : |C| * |z.im| ≤ 1 * (12 / 5 + ε / SR) := mul_le_mul hC_le hzim (abs_nonneg _) (by norm_num)
    have a2 : |Si| * |z.re| ≤ 1 * (12 / 5 + ε / SR) := mul_le_mul hSi_le hzre (abs_nonneg _) (by norm_num)
    linarith
  have hp1_err : |(p.1 : ℝ) / SR - invS * (C * z.re - Si * z.im)| ≤ (6 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
    have hd := abs_ediv_sub_div_le_one ((invSqrtZ k : ℤ) * pr) hSpos
    have h1 : |(p.1 : ℝ) / SR - wR * ((pr : ℝ) / SR)| ≤ 1 / SR := by
      have heq : (p.1 : ℝ) / SR - wR * ((pr : ℝ) / SR) =
          ((p.1 : ℝ) - (((invSqrtZ k : ℤ) * pr : ℤ) : ℝ) / (S : ℝ)) / SR := by
        dsimp only [wR]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right hd hSR0.le
    have h2 : |wR * ((pr : ℝ) / SR) - invS * (C * z.re - Si * z.im)| ≤ (5 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
      rw [show wR * ((pr : ℝ) / SR) - invS * (C * z.re - Si * z.im) =
          wR * ((pr : ℝ) / SR - (C * z.re - Si * z.im)) + (wR - invS) * (C * z.re - Si * z.im) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
      have ha : wR * |(pr : ℝ) / SR - (C * z.re - Si * z.im)| ≤ wR * ((1163 + 2 * ε) / SR) :=
        mul_le_mul_of_nonneg_left hpr_err hw_nn
      have hb : |wR - invS| * |C * z.re - Si * z.im| ≤ (1 / SR) * (5 + 2 * ε / SR) :=
        mul_le_mul hw_err hpr_abs (abs_nonneg _) (by norm_num [SR])
      have hε_small : (1 / SR) * (2 * ε / SR) ≤ 0.5 * ε / SR := by
        have : 2 / SR ≤ 0.5 := by norm_num [SR]
        nlinarith [div_nonneg hε hSR0.le]
      have hring : wR * ((1163 + 2 * ε) / SR) + (1 / SR) * 5 + 0.5 * ε / SR =
          (5 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by ring
      linarith
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hp2_err : |(p.2 : ℝ) / SR - invS * (C * z.im + Si * z.re)| ≤ (6 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
    have hd := abs_ediv_sub_div_le_one ((invSqrtZ k : ℤ) * pi_) hSpos
    have h1 : |(p.2 : ℝ) / SR - wR * ((pi_ : ℝ) / SR)| ≤ 1 / SR := by
      have heq : (p.2 : ℝ) / SR - wR * ((pi_ : ℝ) / SR) =
          ((p.2 : ℝ) - (((invSqrtZ k : ℤ) * pi_ : ℤ) : ℝ) / (S : ℝ)) / SR := by
        dsimp only [wR]; push_cast; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right hd hSR0.le
    have h2 : |wR * ((pi_ : ℝ) / SR) - invS * (C * z.im + Si * z.re)| ≤ (5 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
      rw [show wR * ((pi_ : ℝ) / SR) - invS * (C * z.im + Si * z.re) =
          wR * ((pi_ : ℝ) / SR - (C * z.im + Si * z.re)) + (wR - invS) * (C * z.im + Si * z.re) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hw_nn]
      have ha : wR * |(pi_ : ℝ) / SR - (C * z.im + Si * z.re)| ≤ wR * ((1163 + 2 * ε) / SR) :=
        mul_le_mul_of_nonneg_left hpi_err hw_nn
      have hb : |wR - invS| * |C * z.im + Si * z.re| ≤ (1 / SR) * (5 + 2 * ε / SR) :=
        mul_le_mul hw_err hpi_abs (abs_nonneg _) (by norm_num [SR])
      have hε_small : (1 / SR) * (2 * ε / SR) ≤ 0.5 * ε / SR := by
        have : 2 / SR ≤ 0.5 := by norm_num [SR]
        nlinarith [div_nonneg hε hSR0.le]
      have hring : wR * ((1163 + 2 * ε) / SR) + (1 / SR) * 5 + 0.5 * ε / SR =
          (5 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by ring
      linarith
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  have hexact_eq : exact = ((invS : ℝ) : ℂ) * (((C : ℝ) : ℂ) + ((Si : ℝ) : ℂ) * Complex.I) * z := by
    dsimp only [exact, invS, C, Si, t]; rw [cpow_critLine_eq k hk1]
  have hexact_re : exact.re = invS * (C * z.re - Si * z.im) := by
    rw [hexact_eq]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hexact_im : exact.im = invS * (C * z.im + Si * z.re) := by
    rw [hexact_eq]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  set Δ : ℂ := ((p.1 : ℝ) / SR + ((p.2 : ℝ) / SR) * Complex.I) - exact
  have hΔre : |Δ.re| ≤ (6 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
    have : Δ.re = (p.1 : ℝ) / SR - exact.re := by simp [Δ]
    rw [this, hexact_re]; exact hp1_err
  have hΔim : |Δ.im| ≤ (6 + 1163 * wR + (2 * wR + 0.5) * ε) / SR := by
    have : Δ.im = (p.2 : ℝ) / SR - exact.im := by simp [Δ]
    rw [this, hexact_im]; exact hp2_err
  have hnorm_le : ‖Δ‖ ≤ |Δ.re| + |Δ.im| := Complex.norm_le_abs_re_add_abs_im Δ
  linarith


/-! ## Section 3: Arbitrary-Box Certificate Checker (`certCheckBox` + `certCheckBoxes`) -/

def sumInvSqrtZ20 (q N : ℕ) : ℕ :=
  ((List.range N).foldl (fun acc i =>
    let k := i + 1
    if Nat.gcd k q == 1 then acc + invSqrtZ k else acc) 0) + invSqrtZ N

def checkBoxGridAux20 (tab : List (ℤ × ℤ)) (q N : ℕ) (aZ hZ threshSq : ℤ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let tZ := aZ + (2 * (j : ℤ) + 1) * hZ
    let v := evalApproxZ tab q N tZ
    (threshSq < v.1 * v.1 + v.2 * v.2) && checkBoxGridAux20 tab q N aZ hZ threshSq j

def certCheckBox20 (aZ bZ : ℤ) (q N K : ℕ) (tab : List (ℤ × ℤ)) : Bool :=
  let width : ℕ := (bZ - aZ).toNat
  let hZ : ℕ := width / (2 * K)
  let mu := meanZ tab q
  let muNormZ := normUpZ mu.1 mu.2 + 4 * q
  let M2Z := maxSecondZ tab q + 6 * q * q
  let lipZ := lipBoundZ q N muNormZ
  let TmaxZ : ℕ := max aZ.natAbs bZ.natAbs
  let s0Z : ℕ := Nat.sqrt (250000000000 + TmaxZ * TmaxZ) + 1
  let s1Z : ℕ := Nat.sqrt (2250000000000 + TmaxZ * TmaxZ) + 1
  let sProdZ : ℕ := (s0Z * s1Z) / SN + 1
  let tailZ : ℕ := (2 * sProdZ * M2Z * (invSqrtZ N + 1)) / (3 * N * SN * SN) + 1
  let errZ : ℕ := 9 * (N + 1) + (1168 * sumInvSqrtZ20 q N) / SN + 20 * q + 1164
  let lipErrZ : ℕ := (lipZ * hZ) / SN + 1
  let threshZ : ℤ := ((lipErrZ + tailZ + errZ : ℕ) : ℤ)
  decide (aZ < bZ) && decide (|aZ| ≤ 8 * S) && decide (|bZ| ≤ 8 * S) &&
  (2 ≤ q) && (q ≤ 20) && (1 ≤ N) && (N ≤ 70) && (N % q == 0) &&
  (1 ≤ K) && (width % (2 * K) == 0) && (tab.length == q) &&
  (tab.all (fun p => decide (|p.1| ≤ 1000000 ∧ |p.2| ≤ 1000000))) &&
  ((List.range q).all (fun r => if Nat.gcd r q == 1 then true else (tabGet tab r).1 == 0 && (tabGet tab r).2 == 0)) &&
  decide (|mu.1| ≤ 2400000 ∧ |mu.2| ≤ 2400000) &&
  checkBoxGridAux20 tab q N aZ (hZ : ℤ) (threshZ * threshZ) K

def certCheckBoxes20 (q : ℕ) (tab : List (ℤ × ℤ)) (aZ bZ : ℤ) : List (ℤ × ℤ × ℕ × ℕ) → Bool
  | [] => false
  | [(xZ, yZ, N, K)] =>
    decide (xZ ≤ aZ ∧ bZ ≤ yZ) && certCheckBox20 xZ yZ q N K tab
  | (xZ, yZ, N, K) :: rest =>
    decide (xZ ≤ aZ) && certCheckBox20 xZ yZ q N K tab && certCheckBoxes20 q tab yZ bZ rest

/-! ### Helper Lemmas & Soundness of `certCheckBox` -/

private lemma foldl_pair_add {α : Type*} (l : List α) (f : α → ℤ × ℤ) (init : ℤ × ℤ) :
    l.foldl (fun acc x => (acc.1 + (f x).1, acc.2 + (f x).2)) init =
      (init.1 + (l.map (fun x => (f x).1)).sum, init.2 + (l.map (fun x => (f x).2)).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    exact Prod.ext (by omega) (by omega)

private lemma list_sum_range_eq_finset {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma norm_le_normUpZ (re im : ℤ) :
    ‖((re : ℝ) / SR + ((im : ℝ) / SR) * Complex.I)‖ ≤ ((normUpZ re im : ℕ) : ℝ) / SR := by
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  set z : ℂ := (re : ℝ) / SR + ((im : ℝ) / SR) * Complex.I
  rw [Complex.norm_def, Complex.normSq_apply]
  have hzre : z.re = (re : ℝ) / SR := by simp [z]
  have hzim : z.im = (im : ℝ) / SR := by simp [z]
  rw [hzre, hzim]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : re.natAbs * re.natAbs + im.natAbs * im.natAbs < (normUpZ re im) ^ 2 := by
    unfold normUpZ
    have hlt := Nat.lt_succ_sqrt (re.natAbs * re.natAbs + im.natAbs * im.natAbs)
    nlinarith
  have hsqR : ((re : ℝ) ^ 2 + (im : ℝ) ^ 2) ≤ ((normUpZ re im : ℕ) : ℝ) ^ 2 := by
    have hnat : ((re.natAbs * re.natAbs + im.natAbs * im.natAbs : ℕ) : ℝ) ≤ ((normUpZ re im : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hsq.le
    push_cast at hnat
    have h1 : ((re.natAbs : ℝ)) ^ 2 = (re : ℝ) ^ 2 := by
      have : (re.natAbs : ℝ) = |(re : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this, sq_abs]
    have h2 : ((im.natAbs : ℝ)) ^ 2 = (im : ℝ) ^ 2 := by
      have : (im.natAbs : ℝ) = |(im : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rw [this, sq_abs]
    nlinarith
  have h1 : (re : ℝ) / SR * ((re : ℝ) / SR) + (im : ℝ) / SR * ((im : ℝ) / SR) =
      ((re : ℝ) ^ 2 + (im : ℝ) ^ 2) / SR ^ 2 := by ring
  rw [h1, div_pow]
  exact div_le_div_of_nonneg_right hsqR (by positivity)

private lemma partialSumZ_spec {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    {r : ℕ} (hr : r < q) :
    |((partialSumZ tab r).1 : ℝ) / SR - (charPartialSum χ r).re| ≤ ((r + 1 : ℕ) : ℝ) / SR ∧
    |((partialSumZ tab r).2 : ℝ) / SR - (charPartialSum χ r).im| ≤ ((r + 1 : ℕ) : ℝ) / SR := by
  have hfold := foldl_pair_add (List.range (r + 1)) (tabGet tab) (0, 0)
  have hp1 : ((partialSumZ tab r).1 : ℝ) / SR =
      ∑ k ∈ Finset.range (r + 1), ((tabGet tab k).1 : ℝ) / SR := by
    unfold partialSumZ; rw [hfold]; dsimp only; rw [zero_add, list_sum_range_eq_finset]
    push_cast; rw [Finset.sum_div]
  have hp2 : ((partialSumZ tab r).2 : ℝ) / SR =
      ∑ k ∈ Finset.range (r + 1), ((tabGet tab k).2 : ℝ) / SR := by
    unfold partialSumZ; rw [hfold]; dsimp only; rw [zero_add, list_sum_range_eq_finset]
    push_cast; rw [Finset.sum_div]
  have hc1 : (charPartialSum χ r).re = ∑ k ∈ Finset.range (r + 1), (χ (k : ZMod q)).re := by
    unfold charPartialSum; rw [Complex.re_sum, Nat.range_succ_eq_Icc_zero]
  have hc2 : (charPartialSum χ r).im = ∑ k ∈ Finset.range (r + 1), (χ (k : ZMod q)).im := by
    unfold charPartialSum; rw [Complex.im_sum, Nat.range_succ_eq_Icc_zero]
  constructor
  · rw [hp1, hc1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (r + 1), |((tabGet tab k).1 : ℝ) / SR - (χ (k : ZMod q)).re|
        ≤ ∑ _k ∈ Finset.range (r + 1), (1 / SR) :=
          Finset.sum_le_sum fun k hk => (htab k (by have := Finset.mem_range.mp hk; omega)).1
      _ = ((r + 1 : ℕ) : ℝ) / SR := by simp [div_eq_mul_inv]
  · rw [hp2, hc2, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k ∈ Finset.range (r + 1), |((tabGet tab k).2 : ℝ) / SR - (χ (k : ZMod q)).im|
        ≤ ∑ _k ∈ Finset.range (r + 1), (1 / SR) :=
          Finset.sum_le_sum fun k hk => (htab k (by have := Finset.mem_range.mp hk; omega)).2
      _ = ((r + 1 : ℕ) : ℝ) / SR := by simp [div_eq_mul_inv]

private lemma meanZ_spec {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR) :
    |((meanZ tab q).1 : ℝ) / SR - (charMean χ).re| ≤ ((q + 1 : ℕ) : ℝ) / SR ∧
    |((meanZ tab q).2 : ℝ) / SR - (charMean χ).im| ≤ ((q + 1 : ℕ) : ℝ) / SR := by
  have hq : 0 < q := NeZero.pos q
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  set tot := (List.range q).foldl (fun acc r =>
    let a := partialSumZ tab r; (acc.1 + a.1, acc.2 + a.2)) (0, 0)
  have hfold := foldl_pair_add (List.range q) (partialSumZ tab) (0, 0)
  have ht1 : (tot.1 : ℝ) / SR = ∑ r ∈ Finset.range q, ((partialSumZ tab r).1 : ℝ) / SR := by
    dsimp [tot]; rw [hfold]; dsimp only; rw [zero_add, list_sum_range_eq_finset]
    push_cast; rw [Finset.sum_div]
  have ht2 : (tot.2 : ℝ) / SR = ∑ r ∈ Finset.range q, ((partialSumZ tab r).2 : ℝ) / SR := by
    dsimp [tot]; rw [hfold]; dsimp only; rw [zero_add, list_sum_range_eq_finset]
    push_cast; rw [Finset.sum_div]
  have hcm1 : (charMean χ).re = (∑ r ∈ Finset.range q, (charPartialSum χ r).re) / (q : ℝ) := by
    unfold charMean
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) from (Complex.ofReal_natCast q).symm,
      Complex.div_ofReal_re, Complex.re_sum]
  have hcm2 : (charMean χ).im = (∑ r ∈ Finset.range q, (charPartialSum χ r).im) / (q : ℝ) := by
    unfold charMean
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) from (Complex.ofReal_natCast q).symm,
      Complex.div_ofReal_im, Complex.im_sum]
  constructor
  · have hd := abs_ediv_sub_div_le_one tot.1 hqZ
    have h1 : |((meanZ tab q).1 : ℝ) / SR - ((tot.1 : ℝ) / SR) / (q : ℝ)| ≤ 1 / SR := by
      have heq : ((meanZ tab q).1 : ℝ) / SR - ((tot.1 : ℝ) / SR) / (q : ℝ) =
          (((tot.1.ediv (q : ℤ) : ℤ) : ℝ) - (tot.1 : ℝ) / (q : ℝ)) / SR := by
        unfold meanZ; dsimp [tot]; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right (by simpa using hd) hSR0.le
    have h2 : |((tot.1 : ℝ) / SR) / (q : ℝ) - (charMean χ).re| ≤ (q : ℝ) / SR := by
      rw [ht1, hcm1, ← sub_div, abs_div, abs_of_pos hqR, ← Finset.sum_sub_distrib, div_le_iff₀ hqR]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r ∈ Finset.range q, |((partialSumZ tab r).1 : ℝ) / SR - (charPartialSum χ r).re|
          ≤ ∑ _r ∈ Finset.range q, ((q : ℝ) / SR) := Finset.sum_le_sum fun r hr => by
            have hr' := Finset.mem_range.mp hr
            refine (partialSumZ_spec χ tab htab hr').1.trans ?_
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ q)) hSR0.le
        _ = (q : ℝ) / SR * (q : ℝ) := by simp [mul_comm]
    rw [abs_le] at h1 h2 ⊢; push_cast; constructor <;> linarith
  · have hd := abs_ediv_sub_div_le_one tot.2 hqZ
    have h1 : |((meanZ tab q).2 : ℝ) / SR - ((tot.2 : ℝ) / SR) / (q : ℝ)| ≤ 1 / SR := by
      have heq : ((meanZ tab q).2 : ℝ) / SR - ((tot.2 : ℝ) / SR) / (q : ℝ) =
          (((tot.2.ediv (q : ℤ) : ℤ) : ℝ) - (tot.2 : ℝ) / (q : ℝ)) / SR := by
        unfold meanZ; dsimp [tot]; ring
      rw [heq, abs_div, abs_of_pos hSR0]; exact div_le_div_of_nonneg_right (by simpa using hd) hSR0.le
    have h2 : |((tot.2 : ℝ) / SR) / (q : ℝ) - (charMean χ).im| ≤ (q : ℝ) / SR := by
      rw [ht2, hcm2, ← sub_div, abs_div, abs_of_pos hqR, ← Finset.sum_sub_distrib, div_le_iff₀ hqR]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r ∈ Finset.range q, |((partialSumZ tab r).2 : ℝ) / SR - (charPartialSum χ r).im|
          ≤ ∑ _r ∈ Finset.range q, ((q : ℝ) / SR) := Finset.sum_le_sum fun r hr => by
            have hr' := Finset.mem_range.mp hr
            refine (partialSumZ_spec χ tab htab hr').2.trans ?_
            exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r + 1 ≤ q)) hSR0.le
        _ = (q : ℝ) / SR * (q : ℝ) := by simp [mul_comm]
    rw [abs_le] at h1 h2 ⊢; push_cast; constructor <;> linarith

private lemma secondSumZ_spec {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    {r : ℕ} (hr : r < q) :
    ‖charSecondSum χ r‖ ≤ ((normUpZ (secondSumZ tab q r).1 (secondSumZ tab q r).2 + 6 * q * q : ℕ) : ℝ) / SR := by
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  set mu := meanZ tab q
  have hmu := meanZ_spec χ tab htab
  have hfold := foldl_pair_add (List.range r) (fun j =>
    let a := partialSumZ tab j; (a.1 - mu.1, a.2 - mu.2)) (0, 0)
  have hs1 : (secondSumZ tab q r).1 = ∑ j ∈ Finset.range r, ((partialSumZ tab j).1 - mu.1) := by
    unfold secondSumZ; rw [hfold]; simp [list_sum_range_eq_finset, mu]
  have hs2 : (secondSumZ tab q r).2 = ∑ j ∈ Finset.range r, ((partialSumZ tab j).2 - mu.2) := by
    unfold secondSumZ; rw [hfold]; simp [list_sum_range_eq_finset, mu]
  have hcs_re : (charSecondSum χ r).re = ∑ j ∈ Finset.range r, ((charPartialSum χ j).re - (charMean χ).re) := by
    unfold charSecondSum; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hcs_im : (charSecondSum χ r).im = ∑ j ∈ Finset.range r, ((charPartialSum χ j).im - (charMean χ).im) := by
    unfold charSecondSum; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => by simp
  have hre : |((secondSumZ tab q r).1 : ℝ) / SR - (charSecondSum χ r).re| ≤ (3 * (q : ℝ) ^ 2) / SR := by
    rw [hs1, hcs_re, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range r, |(((partialSumZ tab j).1 - mu.1 : ℤ) : ℝ) / SR - ((charPartialSum χ j).re - (charMean χ).re)|
        ≤ ∑ _j ∈ Finset.range r, (3 * (q : ℝ) / SR) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjq : j < q := (Finset.mem_range.mp hj).trans hr
          push_cast; rw [sub_div]
          have hp := (partialSumZ_spec χ tab htab hjq).1
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
          have hjp : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ q)
          have heq : (((partialSumZ tab j).1 : ℝ) / SR - (mu.1 : ℝ) / SR) -
              ((charPartialSum χ j).re - (charMean χ).re) =
              (((partialSumZ tab j).1 : ℝ) / SR - (charPartialSum χ j).re) -
              ((mu.1 : ℝ) / SR - (charMean χ).re) := by ring
          rw [heq]
          refine (abs_sub _ _).trans ?_
          have h1 : |((partialSumZ tab j).1 : ℝ) / SR - (charPartialSum χ j).re| ≤ (q : ℝ) / SR :=
            hp.trans (div_le_div_of_nonneg_right hjp hSR0.le)
          have h2 : |(mu.1 : ℝ) / SR - (charMean χ).re| ≤ (2 * (q : ℝ)) / SR := by
            refine hmu.1.trans (div_le_div_of_nonneg_right ?_ hSR0.le); push_cast; linarith
          linarith
      _ = (r : ℝ) * (3 * (q : ℝ) / SR) := by simp
      _ ≤ (q : ℝ) * (3 * (q : ℝ) / SR) := by gcongr
      _ = (3 * (q : ℝ) ^ 2) / SR := by ring
  have him : |((secondSumZ tab q r).2 : ℝ) / SR - (charSecondSum χ r).im| ≤ (3 * (q : ℝ) ^ 2) / SR := by
    rw [hs2, hcs_im, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range r, |(((partialSumZ tab j).2 - mu.2 : ℤ) : ℝ) / SR - ((charPartialSum χ j).im - (charMean χ).im)|
        ≤ ∑ _j ∈ Finset.range r, (3 * (q : ℝ) / SR) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjq : j < q := (Finset.mem_range.mp hj).trans hr
          push_cast; rw [sub_div]
          have hp := (partialSumZ_spec χ tab htab hjq).2
          have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (NeZero.pos q)
          have hjp : ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ q)
          have heq : (((partialSumZ tab j).2 : ℝ) / SR - (mu.2 : ℝ) / SR) -
              ((charPartialSum χ j).im - (charMean χ).im) =
              (((partialSumZ tab j).2 : ℝ) / SR - (charPartialSum χ j).im) -
              ((mu.2 : ℝ) / SR - (charMean χ).im) := by ring
          rw [heq]
          refine (abs_sub _ _).trans ?_
          have h1 : |((partialSumZ tab j).2 : ℝ) / SR - (charPartialSum χ j).im| ≤ (q : ℝ) / SR :=
            hp.trans (div_le_div_of_nonneg_right hjp hSR0.le)
          have h2 : |(mu.2 : ℝ) / SR - (charMean χ).im| ≤ (2 * (q : ℝ)) / SR := by
            refine hmu.2.trans (div_le_div_of_nonneg_right ?_ hSR0.le); push_cast; linarith
          linarith
      _ = (r : ℝ) * (3 * (q : ℝ) / SR) := by simp
      _ ≤ (q : ℝ) * (3 * (q : ℝ) / SR) := by gcongr
      _ = (3 * (q : ℝ) ^ 2) / SR := by ring
  set bz : ℂ := ((secondSumZ tab q r).1 : ℝ) / SR + (((secondSumZ tab q r).2 : ℝ) / SR) * Complex.I
  have hdiff : ‖bz - charSecondSum χ r‖ ≤ (6 * (q : ℝ) ^ 2) / SR := by
    have hle := Complex.norm_le_abs_re_add_abs_im (bz - charSecondSum χ r)
    have hr1 : (bz - charSecondSum χ r).re = ((secondSumZ tab q r).1 : ℝ) / SR - (charSecondSum χ r).re := by simp [bz]
    have hi1 : (bz - charSecondSum χ r).im = ((secondSumZ tab q r).2 : ℝ) / SR - (charSecondSum χ r).im := by simp [bz]
    rw [hr1, hi1] at hle; linarith
  have htri : ‖charSecondSum χ r‖ ≤ ‖bz‖ + ‖bz - charSecondSum χ r‖ := by
    calc ‖charSecondSum χ r‖ = ‖bz - (bz - charSecondSum χ r)‖ := by ring_nf
      _ ≤ ‖bz‖ + ‖bz - charSecondSum χ r‖ := norm_sub_le _ _
  have hbz := norm_le_normUpZ (secondSumZ tab q r).1 (secondSumZ tab q r).2
  push_cast
  have hq2 : (6 * (q : ℝ) * (q : ℝ)) = 6 * (q : ℝ) ^ 2 := by ring
  linarith

private lemma foldl_max_ge {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    ∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    have hinit : ∀ (m : List α) (u : ℕ), u ≤ m.foldl (fun acc y => max acc (f y)) u := by
      intro m
      induction m with
      | nil => intro u; exact le_rfl
      | cons b s ihs => intro u; exact (le_max_left u (f b)).trans (ihs _)
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · simp only [List.foldl_cons]
      exact (le_max_right init (f x)).trans (hinit t _)
    · simp only [List.foldl_cons]
      exact ih (max init (f a)) x hxt

private lemma foldl_add_nat_eq {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma checkBoxGridAux_spec (tab : List (ℤ × ℤ)) (q N : ℕ) (aZ hZ threshSq : ℤ) :
    ∀ n : ℕ, checkBoxGridAux20 tab q N aZ hZ threshSq n = true →
      ∀ j < n,
        let tZ := aZ + (2 * (j : ℤ) + 1) * hZ
        let v := evalApproxZ tab q N tZ
        threshSq < v.1 * v.1 + v.2 * v.2 := by
  intro n
  induction n with
  | zero => intro _ j hj; omega
  | succ n ih =>
    intro h j hj
    unfold checkBoxGridAux20 at h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · simpa using h.1

set_option maxHeartbeats 500000 in
private lemma certBox_mu_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    let mu := meanZ tab q
    let muNormZ := normUpZ mu.1 mu.2 + 4 * q
    ‖charMean χ‖ ≤ (muNormZ : ℝ) / SR := by
  intro mu muNormZ
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hmu := meanZ_spec χ tab htab
  set mz : ℂ := (mu.1 : ℝ) / SR + ((mu.2 : ℝ) / SR) * Complex.I
  have hdiff : ‖mz - charMean χ‖ ≤ (4 * (q : ℝ)) / SR := by
    have hle := Complex.norm_le_abs_re_add_abs_im (mz - charMean χ)
    have hr : (mz - charMean χ).re = (mu.1 : ℝ) / SR - (charMean χ).re := by simp [mz]
    have hi : (mz - charMean χ).im = (mu.2 : ℝ) / SR - (charMean χ).im := by simp [mz]
    rw [hr, hi] at hle
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have h1 : |(mu.1 : ℝ) / SR - (charMean χ).re| ≤ (2 * (q : ℝ)) / SR := by
      refine hmu.1.trans (div_le_div_of_nonneg_right ?_ hSR0.le); push_cast; linarith
    have h2 : |(mu.2 : ℝ) / SR - (charMean χ).im| ≤ (2 * (q : ℝ)) / SR := by
      refine hmu.2.trans (div_le_div_of_nonneg_right ?_ hSR0.le); push_cast; linarith
    linarith
  have htri : ‖charMean χ‖ ≤ ‖mz‖ + ‖mz - charMean χ‖ := by
    calc ‖charMean χ‖ = ‖mz - (mz - charMean χ)‖ := by ring_nf
      _ ≤ ‖mz‖ + ‖mz - charMean χ‖ := norm_sub_le _ _
  have hmz := norm_le_normUpZ mu.1 mu.2
  dsimp [muNormZ]; push_cast; linarith

set_option maxHeartbeats 500000 in
private lemma certBox_M2 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    let M2Z := maxSecondZ tab q + 6 * q * q
    ∀ m : ℕ, ‖charSecondSum χ m‖ ≤ (M2Z : ℝ) / SR := by
  intro M2Z
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  intro m
  rw [charSecondSum_mod hχ m]
  have hr : m % q < q := Nat.mod_lt m (NeZero.pos q)
  have h1 := secondSumZ_spec χ tab htab hr
  have hmax : normUpZ (secondSumZ tab q (m % q)).1 (secondSumZ tab q (m % q)).2 ≤ maxSecondZ tab q :=
    foldl_max_ge (List.range q) (fun r => normUpZ (secondSumZ tab q r).1 (secondSumZ tab q r).2) 0 (m % q)
      (List.mem_range.mpr hr)
  refine h1.trans (div_le_div_of_nonneg_right ?_ hSR0.le)
  exact_mod_cast (by omega : normUpZ (secondSumZ tab q (m % q)).1 (secondSumZ tab q (m % q)).2 + 6 * q * q ≤ M2Z)

set_option maxHeartbeats 500000 in
private lemma certBox_term_le : ∀ k : ℕ, 1 ≤ k →
    Real.log (k : ℝ) / Real.sqrt (k : ℝ) ≤
      (((logHi k * (invSqrtZ k + 1)) / SN + 1 : ℕ) : ℝ) / SR := by
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  intro k hk
  have hlog := (logLo_le_log_le_logHi hk).2
  have hsq := (invSqrtZ_spec hk).2
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
  have hmul : Real.log (k : ℝ) * (1 / Real.sqrt (k : ℝ)) ≤
      (((logHi k : ℕ) : ℝ) / SR) * (((invSqrtZ k + 1 : ℕ) : ℝ) / SR) :=
    mul_le_mul hlog hsq (by positivity) (by positivity)
  rw [mul_one_div] at hmul
  refine hmul.trans ?_
  have hdiv : (logHi k * (invSqrtZ k + 1) : ℕ) ≤ ((logHi k * (invSqrtZ k + 1)) / SN + 1) * SN := by
    have h1 := Nat.div_add_mod (logHi k * (invSqrtZ k + 1)) SN
    have h2 := Nat.mod_lt (logHi k * (invSqrtZ k + 1)) (by decide : 0 < SN)
    nlinarith
  have hdivR : ((logHi k : ℕ) : ℝ) * ((invSqrtZ k + 1 : ℕ) : ℝ) ≤
      (((logHi k * (invSqrtZ k + 1)) / SN + 1 : ℕ) : ℝ) * SR := by
    have h1 : (((logHi k * (invSqrtZ k + 1) : ℕ) : ℝ)) ≤
        ((((logHi k * (invSqrtZ k + 1)) / SN + 1) * SN : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at h1 ⊢; linarith
  calc ((logHi k : ℕ) : ℝ) / SR * (((invSqrtZ k + 1 : ℕ) : ℝ) / SR)
      = (((logHi k : ℕ) : ℝ) * ((invSqrtZ k + 1 : ℕ) : ℝ)) / (SR * SR) := by ring
    _ ≤ ((((logHi k * (invSqrtZ k + 1)) / SN + 1 : ℕ) : ℝ) * SR) / (SR * SR) :=
        div_le_div_of_nonneg_right hdivR (by positivity)
    _ = (((logHi k * (invSqrtZ k + 1)) / SN + 1 : ℕ) : ℝ) / SR := by field_simp [hSR0.ne']

set_option maxHeartbeats 500000 in
private lemma certBox_lip {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    let mu := meanZ tab q
    let muNormZ := normUpZ mu.1 mu.2 + 4 * q
    let lipZ := lipBoundZ q N muNormZ
    ‖charMean χ‖ ≤ (muNormZ : ℝ) / SR →
    (∑ k ∈ Finset.Icc 1 N, ‖χ (k : ZMod q)‖ * (Real.log (k : ℝ) / Real.sqrt (k : ℝ))) +
      ‖charMean χ‖ * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ≤ (lipZ : ℝ) / SR := by
  intro mu muNormZ lipZ hmu_norm
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hN1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hterm_le := certBox_term_le
  have hs1 : ∑ k ∈ Finset.Icc 1 N, ‖χ (k : ZMod q)‖ * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) ≤
      (((List.range N).foldl (fun acc i =>
        let k := i + 1
        if Nat.gcd k q == 1 then acc + ((logHi k * (invSqrtZ k + 1)) / SN + 1) else acc) 0 : ℕ) : ℝ) / SR := by
    have hfold := foldl_add_nat_eq (List.range N) (fun i =>
      let k := i + 1
      if Nat.gcd k q == 1 then ((logHi k * (invSqrtZ k + 1)) / SN + 1) else 0) 0
    have hfeq : (List.range N).foldl (fun acc i =>
        let k := i + 1
        if Nat.gcd k q == 1 then acc + ((logHi k * (invSqrtZ k + 1)) / SN + 1) else acc) 0 =
        (List.range N).foldl (fun acc i =>
          acc + (let k := i + 1
            if Nat.gcd k q == 1 then ((logHi k * (invSqrtZ k + 1)) / SN + 1) else 0)) 0 := by
      congr 1; ext acc i; dsimp only; split_ifs <;> omega
    rw [hfeq, hfold, zero_add, list_sum_range_eq_finset, Nat.cast_sum, Finset.sum_div]
    have hshift : ∑ k ∈ Finset.Icc 1 N, ‖χ (k : ZMod q)‖ * (Real.log (k : ℝ) / Real.sqrt (k : ℝ)) =
        ∑ i ∈ Finset.range N, ‖χ ((i + 1 : ℕ) : ZMod q)‖ * (Real.log ((i + 1 : ℕ) : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro i hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
    rw [hshift]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hcop : Nat.Coprime (i + 1) q
    · have hb : (Nat.gcd (i + 1) q == 1) = true := beq_iff_eq.mpr hcop
      simp only [hb, ↓reduceIte]
      have hnorm1 : ‖χ ((i + 1 : ℕ) : ZMod q)‖ ≤ 1 := χ.norm_le_one _
      have hpos : 0 ≤ Real.log ((i + 1 : ℕ) : ℝ) / Real.sqrt ((i + 1 : ℕ) : ℝ) :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ i + 1))) (Real.sqrt_nonneg _)
      exact (mul_le_of_le_one_left hpos hnorm1).trans (hterm_le (i + 1) (by omega))
    · have hb : (Nat.gcd (i + 1) q == 1) = false := beq_false_of_ne hcop
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
      have hz : χ ((i + 1 : ℕ) : ZMod q) = 0 := by
        simpa using (χ.apply_eq_zero_iff ((i + 1 : ℕ) : ℤ)).2 (fun h => hcop (Nat.isCoprime_iff_coprime.mp h))
      rw [hz, norm_zero, zero_mul]
  have hs2 : ‖charMean χ‖ * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ≤
      (((muNormZ * ((logHi N * (invSqrtZ N + 1)) / SN + 1)) / SN + 1 : ℕ) : ℝ) / SR := by
    have h1 := mul_le_mul hmu_norm (hterm_le N hN1)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) (Real.sqrt_nonneg _)) (by positivity)
    refine h1.trans ?_
    set A := (logHi N * (invSqrtZ N + 1)) / SN + 1
    have hdiv : muNormZ * A ≤ ((muNormZ * A) / SN + 1) * SN := by
      have h1 := Nat.div_add_mod (muNormZ * A) SN
      have h2 := Nat.mod_lt (muNormZ * A) (by decide : 0 < SN)
      nlinarith
    have hdivR : (muNormZ : ℝ) * (A : ℝ) ≤ (((muNormZ * A) / SN + 1 : ℕ) : ℝ) * SR := by
      have hR : ((muNormZ * A : ℕ) : ℝ) ≤ ((((muNormZ * A) / SN + 1) * SN : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hR ⊢; linarith
    calc (muNormZ : ℝ) / SR * ((A : ℝ) / SR)
        = ((muNormZ : ℝ) * (A : ℝ)) / (SR * SR) := by ring
      _ ≤ ((((muNormZ * A) / SN + 1 : ℕ) : ℝ) * SR) / (SR * SR) := div_le_div_of_nonneg_right hdivR (by positivity)
      _ = (((muNormZ * A) / SN + 1 : ℕ) : ℝ) / SR := by field_simp [hSR0.ne']
  have hlip_eq : (lipZ : ℝ) / SR =
      (((List.range N).foldl (fun acc i =>
        let k := i + 1
        if Nat.gcd k q == 1 then acc + ((logHi k * (invSqrtZ k + 1)) / SN + 1) else acc) 0 : ℕ) : ℝ) / SR +
      (((muNormZ * ((logHi N * (invSqrtZ N + 1)) / SN + 1)) / SN + 1 : ℕ) : ℝ) / SR := by
    dsimp only [lipZ, lipBoundZ]; push_cast; ring
  linarith

private lemma nat_le_div_succ_mul (a b : ℕ) (hb : 0 < b) : a ≤ (a / b + 1) * b := by
  have h1 := Nat.div_add_mod a b
  have h2 := Nat.mod_lt a hb
  have h3 : (a / b + 1) * b = b * (a / b) + b := by ring
  omega

private lemma sqrt_div_SR_le (c TmaxZ : ℕ) :
    Real.sqrt (((c : ℝ) + (TmaxZ : ℝ) ^ 2) / SR ^ 2) ≤
      ((Nat.sqrt (c + TmaxZ * TmaxZ) + 1 : ℕ) : ℝ) / SR := by
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hlt : c + TmaxZ * TmaxZ ≤ (Nat.sqrt (c + TmaxZ * TmaxZ) + 1) * (Nat.sqrt (c + TmaxZ * TmaxZ) + 1) :=
    (Nat.lt_succ_sqrt _).le
  have hR : ((c + TmaxZ * TmaxZ : ℕ) : ℝ) ≤
      (((Nat.sqrt (c + TmaxZ * TmaxZ) + 1) * (Nat.sqrt (c + TmaxZ * TmaxZ) + 1) : ℕ) : ℝ) := by
    exact_mod_cast hlt
  push_cast at hR ⊢
  rw [sq, sq]
  exact hR

private lemma certBox_tail_core (N M2Z TmaxZ : ℕ) (hN1 : 1 ≤ N) :
    let s0Z : ℕ := Nat.sqrt (250000000000 + TmaxZ * TmaxZ) + 1
    let s1Z : ℕ := Nat.sqrt (2250000000000 + TmaxZ * TmaxZ) + 1
    let sProdZ : ℕ := (s0Z * s1Z) / SN + 1
    let tailZ : ℕ := (2 * sProdZ * M2Z * (invSqrtZ N + 1)) / (3 * N * SN * SN) + 1
    let Tmax : ℝ := (TmaxZ : ℝ) / SR
    Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
      ((3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ (tailZ : ℝ) / SR := by
  intro s0Z s1Z sProdZ tailZ Tmax
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hSNSR : (SN : ℝ) = SR := by unfold SN SR; norm_num
  have hs0_le : Real.sqrt (1 / 4 + Tmax ^ 2) ≤ (s0Z : ℝ) / SR := by
    have heq : 1 / 4 + Tmax ^ 2 = (((250000000000 : ℕ) : ℝ) + (TmaxZ : ℝ) ^ 2) / SR ^ 2 := by
      dsimp [Tmax, SR]; ring
    rw [heq]; exact sqrt_div_SR_le 250000000000 TmaxZ
  have hs1_le : Real.sqrt (9 / 4 + Tmax ^ 2) ≤ (s1Z : ℝ) / SR := by
    have heq : 9 / 4 + Tmax ^ 2 = (((2250000000000 : ℕ) : ℝ) + (TmaxZ : ℝ) ^ 2) / SR ^ 2 := by
      dsimp [Tmax, SR]; ring
    rw [heq]; exact sqrt_div_SR_le 2250000000000 TmaxZ
  have hsProd_le : Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) ≤ (sProdZ : ℝ) / SR := by
    have h1 : Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) ≤ ((s0Z : ℝ) / SR) * ((s1Z : ℝ) / SR) :=
      mul_le_mul hs0_le hs1_le (Real.sqrt_nonneg _) (by positivity)
    refine h1.trans ?_
    have hdiv : s0Z * s1Z ≤ sProdZ * SN := nat_le_div_succ_mul (s0Z * s1Z) SN (by decide)
    have hdivR : (s0Z : ℝ) * (s1Z : ℝ) ≤ (sProdZ : ℝ) * SR := by
      have hR : ((s0Z * s1Z : ℕ) : ℝ) ≤ ((sProdZ * SN : ℕ) : ℝ) := by exact_mod_cast hdiv
      push_cast at hR
      simpa [SR] using hR
    calc ((s0Z : ℝ) / SR) * ((s1Z : ℝ) / SR) = ((s0Z : ℝ) * (s1Z : ℝ)) / (SR * SR) := by ring
      _ ≤ ((sProdZ : ℝ) * SR) / (SR * SR) := div_le_div_of_nonneg_right hdivR (by positivity)
      _ = (sProdZ : ℝ) / SR := by field_simp [hSR0.ne']
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hpow32 : (N : ℝ) ^ (3 / 2 : ℝ) = (N : ℝ) * Real.sqrt (N : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hNpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hinvN : 1 / Real.sqrt (N : ℝ) ≤ ((invSqrtZ N + 1 : ℕ) : ℝ) / SR := (invSqrtZ_spec hN1).2
  have hstep1 : Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
      ((3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤
      (2 : ℝ) * ((sProdZ : ℝ) / SR) * ((M2Z : ℝ) / SR) * (((invSqrtZ N + 1 : ℕ) : ℝ) / SR) / (3 * (N : ℝ)) := by
    rw [hpow32]
    have h1 : Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
          ((3 / 2 : ℝ) * ((N : ℝ) * Real.sqrt (N : ℝ))) =
        2 * (Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2)) *
          ((M2Z : ℝ) / SR) * (1 / Real.sqrt (N : ℝ)) / (3 * (N : ℝ)) := by
      field_simp [hNpos.ne', (Real.sqrt_pos.mpr hNpos).ne']
    rw [h1]
    gcongr
  refine hstep1.trans ?_
  have hSNpos : 0 < SN := by decide
  have hden_pos : 0 < 3 * N * SN * SN := by positivity
  have hdiv : 2 * sProdZ * M2Z * (invSqrtZ N + 1) ≤ tailZ * (3 * N * SN * SN) :=
    nat_le_div_succ_mul (2 * sProdZ * M2Z * (invSqrtZ N + 1)) (3 * N * SN * SN) hden_pos
  have hdivR : (2 : ℝ) * (sProdZ : ℝ) * (M2Z : ℝ) * ((invSqrtZ N + 1 : ℕ) : ℝ) ≤
      (tailZ : ℝ) * (3 * (N : ℝ) * SR * SR) := by
    have hR : ((2 * sProdZ * M2Z * (invSqrtZ N + 1) : ℕ) : ℝ) ≤ ((tailZ * (3 * N * SN * SN) : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast at hR ⊢
    simpa [SR] using hR
  have hden0 : (0 : ℝ) < 3 * (N : ℝ) * SR * SR * SR := by positivity
  calc (2 : ℝ) * ((sProdZ : ℝ) / SR) * ((M2Z : ℝ) / SR) * (((invSqrtZ N + 1 : ℕ) : ℝ) / SR) / (3 * (N : ℝ))
      = (2 * (sProdZ : ℝ) * (M2Z : ℝ) * ((invSqrtZ N + 1 : ℕ) : ℝ)) / (3 * (N : ℝ) * SR * SR * SR) := by ring
    _ ≤ ((tailZ : ℝ) * (3 * (N : ℝ) * SR * SR)) / (3 * (N : ℝ) * SR * SR * SR) :=
        div_le_div_of_nonneg_right hdivR hden0.le
    _ = (tailZ : ℝ) / SR := by field_simp [hNpos.ne', hSR0.ne']

private lemma certBox_tail {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    let M2Z := maxSecondZ tab q + 6 * q * q
    let TmaxZ : ℕ := max aZ.natAbs bZ.natAbs
    let s0Z : ℕ := Nat.sqrt (250000000000 + TmaxZ * TmaxZ) + 1
    let s1Z : ℕ := Nat.sqrt (2250000000000 + TmaxZ * TmaxZ) + 1
    let sProdZ : ℕ := (s0Z * s1Z) / SN + 1
    let tailZ : ℕ := (2 * sProdZ * M2Z * (invSqrtZ N + 1)) / (3 * N * SN * SN) + 1
    let Tmax : ℝ := (TmaxZ : ℝ) / SR
    Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
      ((3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ (tailZ : ℝ) / SR := by
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hN1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  exact certBox_tail_core N (maxSecondZ tab q + 6 * q * q) (max aZ.natAbs bZ.natAbs) hN1

set_option maxHeartbeats 500000 in
private lemma certBox_lipErr {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    let width : ℕ := (bZ - aZ).toNat
    let hZ : ℕ := width / (2 * K)
    let mu := meanZ tab q
    let muNormZ := normUpZ mu.1 mu.2 + 4 * q
    let lipZ := lipBoundZ q N muNormZ
    let lipErrZ : ℕ := (lipZ * hZ) / SN + 1
    ((lipZ : ℝ) / SR) * ((hZ : ℝ) / SR) ≤ (lipErrZ : ℝ) / SR := by
  intro width hZ mu muNormZ lipZ lipErrZ
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hdiv : lipZ * hZ ≤ lipErrZ * SN := by
    dsimp [lipErrZ]
    have := Nat.div_add_mod (lipZ * hZ) SN
    have := Nat.mod_lt (lipZ * hZ) (by decide : 0 < SN)
    nlinarith
  have hdivR : (lipZ : ℝ) * (hZ : ℝ) ≤ (lipErrZ : ℝ) * SR := by
    have hR : ((lipZ * hZ : ℕ) : ℝ) ≤ ((lipErrZ * SN : ℕ) : ℝ) := by exact_mod_cast hdiv
    push_cast at hR; dsimp [SN, SR] at hR ⊢; linarith
  calc ((lipZ : ℝ) / SR) * ((hZ : ℝ) / SR) = ((lipZ : ℝ) * (hZ : ℝ)) / (SR * SR) := by ring
    _ ≤ ((lipErrZ : ℝ) * SR) / (SR * SR) := div_le_div_of_nonneg_right hdivR (by positivity)
    _ = (lipErrZ : ℝ) / SR := by field_simp [hSR0.ne']

set_option maxHeartbeats 500000 in
private lemma certBox_cell {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true)
    (t : ℝ) (hta : (aZ : ℝ) / SR ≤ t) (htb : t ≤ (bZ : ℝ) / SR) :
    let width : ℕ := (bZ - aZ).toNat
    let hZ : ℕ := width / (2 * K)
    let TmaxZ : ℕ := max aZ.natAbs bZ.natAbs
    let Tmax : ℝ := (TmaxZ : ℝ) / SR
    ∃ j : ℕ, j < K ∧ |aZ + (2 * (j : ℤ) + 1) * (hZ : ℤ)| ≤ 8 * S ∧ |t| ≤ Tmax ∧
      |t - ((aZ + (2 * (j : ℤ) + 1) * (hZ : ℤ) : ℤ) : ℝ) / SR| ≤ (hZ : ℝ) / SR := by
  intro width hZ TmaxZ Tmax
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ha8⟩, hb8⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hK1⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hwidth_pos : 0 < width := by dsimp [width]; omega
  have hKh : (2 * K) * hZ = width := by
    have h1 := Nat.div_add_mod width (2 * K)
    dsimp [hZ]; nlinarith
  have hZpos : 0 < hZ := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hKh; omega
  have hwidthZ : (width : ℤ) = bZ - aZ := Int.toNat_of_nonneg (by omega)
  have hKhZ : 2 * (K : ℤ) * (hZ : ℤ) = bZ - aZ := by
    have : ((2 * K * hZ : ℕ) : ℤ) = (width : ℤ) := by exact_mod_cast hKh
    push_cast at this; linarith
  have hKhR : 2 * (K : ℝ) * ((hZ : ℝ) / SR) = (bZ : ℝ) / SR - (aZ : ℝ) / SR := by
    have h1 : (2 * (K : ℝ) * (hZ : ℝ)) = (bZ : ℝ) - (aZ : ℝ) := by exact_mod_cast hKhZ
    linarith [show 2 * (K : ℝ) * ((hZ : ℝ) / SR) = (2 * (K : ℝ) * (hZ : ℝ)) / SR by ring,
      show (bZ : ℝ) / SR - (aZ : ℝ) / SR = ((bZ : ℝ) - (aZ : ℝ)) / SR by ring,
      congrArg (· / SR) h1]
  have hstepR : (0 : ℝ) < 2 * ((hZ : ℝ) / SR) := by positivity
  let j := min (K - 1) ⌊(t - (aZ : ℝ) / SR) / (2 * ((hZ : ℝ) / SR))⌋₊
  have hjK : j < K := by dsimp [j]; omega
  let tZ : ℤ := aZ + (2 * (j : ℤ) + 1) * (hZ : ℤ)
  have htZ_lo : aZ ≤ tZ := by dsimp [tZ]; nlinarith
  have htZ_hi : tZ ≤ bZ := by
    have : (2 * (j : ℤ) + 1) * (hZ : ℤ) ≤ 2 * (K : ℤ) * (hZ : ℤ) := by
      have : 2 * (j : ℤ) + 1 ≤ 2 * (K : ℤ) := by omega
      nlinarith
    dsimp [tZ]; linarith
  have htZ_abs : |tZ| ≤ 8 * S := by
    rw [abs_le] at ha8 hb8 ⊢; constructor <;> omega
  have ht_Tmax : |t| ≤ Tmax := by
    have haT : -(Tmax : ℝ) ≤ (aZ : ℝ) / SR := by
      have h1 : aZ.natAbs ≤ TmaxZ := le_max_left _ _
      have h2 : -(aZ.natAbs : ℤ) ≤ aZ := neg_le_of_neg_le (by have := Int.le_natAbs (a := -aZ); simpa using this)
      have h3 : -(TmaxZ : ℝ) ≤ (aZ : ℝ) := by exact_mod_cast (by omega : -(TmaxZ : ℤ) ≤ aZ)
      dsimp [Tmax]; rw [← neg_div]; exact div_le_div_of_nonneg_right h3 hSR0.le
    have hbT : (bZ : ℝ) / SR ≤ Tmax := by
      have h1 : bZ.natAbs ≤ TmaxZ := le_max_right _ _
      have h3 : (bZ : ℝ) ≤ (TmaxZ : ℝ) := by exact_mod_cast (by omega : bZ ≤ (TmaxZ : ℤ))
      dsimp [Tmax]; exact div_le_div_of_nonneg_right h3 hSR0.le
    rw [abs_le]; constructor <;> linarith
  set t₀ : ℝ := (tZ : ℝ) / SR
  have ht₀_eq : t₀ = (aZ : ℝ) / SR + (2 * (j : ℝ) + 1) * ((hZ : ℝ) / SR) := by
    dsimp [t₀, tZ]; push_cast; ring
  have hdist : |t - t₀| ≤ (hZ : ℝ) / SR := by
    set qf := (t - (aZ : ℝ) / SR) / (2 * ((hZ : ℝ) / SR))
    have hqf_nn : 0 ≤ qf := div_nonneg (by linarith) hstepR.le
    have hqf_le : qf ≤ (K : ℝ) := by
      dsimp [qf]; rw [div_le_iff₀ hstepR]; linarith
    by_cases hfl : ⌊qf⌋₊ ≤ K - 1
    · have hj_eq : j = ⌊qf⌋₊ := min_eq_right hfl
      have hj_le : (j : ℝ) ≤ qf := by rw [hj_eq]; exact Nat.floor_le hqf_nn
      have hqf_lt : qf < (j : ℝ) + 1 := by rw [hj_eq]; exact Nat.lt_floor_add_one qf
      have hlo : (j : ℝ) * (2 * ((hZ : ℝ) / SR)) ≤ t - (aZ : ℝ) / SR := (le_div_iff₀ hstepR).mp hj_le
      have hhi : t - (aZ : ℝ) / SR < ((j : ℝ) + 1) * (2 * ((hZ : ℝ) / SR)) := (div_lt_iff₀ hstepR).mp hqf_lt
      rw [ht₀_eq, abs_le]; constructor <;> linarith
    · have hj_eq : j = K - 1 := by dsimp only [j, qf] at hfl ⊢; exact min_eq_left (by omega)
      have hK_le : (K : ℝ) - 1 ≤ qf := by
        have h1 : K ≤ ⌊qf⌋₊ := by omega
        have h2 : (K : ℝ) ≤ (⌊qf⌋₊ : ℝ) := by exact_mod_cast h1
        linarith [Nat.floor_le hqf_nn]
      have hjR : (j : ℝ) = (K : ℝ) - 1 := by rw [hj_eq, Nat.cast_sub hK1, Nat.cast_one]
      have hlo : ((K : ℝ) - 1) * (2 * ((hZ : ℝ) / SR)) ≤ t - (aZ : ℝ) / SR := (le_div_iff₀ hstepR).mp hK_le
      rw [ht₀_eq, hjR, abs_le]; constructor <;> linarith
  exact ⟨j, hjK, htZ_abs, ht_Tmax, hdist⟩

set_option maxHeartbeats 500000 in
private lemma certBox_tab_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    ∀ r < q, |(tabGet tab r).1| ≤ 1200000 ∧ |(tabGet tab r).2| ≤ 1200000 := by
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, htab_bnd⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  intro r hr
  have hr' : r < tab.length := by omega
  have hmem : tab[r] ∈ tab := List.getElem_mem hr'
  have hb := htab_bnd tab[r] hmem
  have hget : tabGet tab r = tab[r] := by unfold tabGet; rw [List.getD_eq_getElem _ _ hr']
  rw [hget]; constructor <;> linarith [hb.1, hb.2]

set_option maxHeartbeats 500000 in
private lemma certBox_sum_err {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true)
    (tZ : ℤ) (htZ_abs : |tZ| ≤ 8 * S) :
    let t₀ : ℝ := (tZ : ℝ) / SR
    let termZ : ℕ → ℤ × ℤ := fun i =>
      let k := i + 1
      let u := tabGet tab (k % q)
      if u.1 == 0 && u.2 == 0 then (0, 0) else evalTermZ k u.1 u.2 tZ
    ‖∑ i ∈ Finset.range N,
      ((((termZ i).1 : ℝ) / SR + (((termZ i).2 : ℝ) / SR) * Complex.I) -
        ((i + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * χ ((i + 1 : ℕ) : ZMod q))‖ ≤
      (9 * (N : ℝ) + 1168 * (((List.range N).foldl (fun acc i =>
        let k := i + 1; if Nat.gcd k q == 1 then acc + invSqrtZ k else acc) 0 : ℕ) : ℝ) / SR) / SR := by
  intro t₀ termZ
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hnoncop_zero⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have htab_all := certBox_tab_bound hχ aZ bZ N K tab htab hcert
  refine (norm_sum_le _ _).trans ?_
  have hfold_s := foldl_add_nat_eq (List.range N) (fun i =>
    let k := i + 1; if Nat.gcd k q == 1 then invSqrtZ k else 0) 0
  have hfeq_s : (List.range N).foldl (fun acc i =>
      let k := i + 1; if Nat.gcd k q == 1 then acc + invSqrtZ k else acc) 0 =
      (List.range N).foldl (fun acc i =>
        acc + (let k := i + 1; if Nat.gcd k q == 1 then invSqrtZ k else 0)) 0 := by
    congr 1; ext acc i; dsimp only; split_ifs <;> omega
  rw [hfeq_s, hfold_s, zero_add, list_sum_range_eq_finset, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  have hrhs : (9 * (N : ℝ) + ∑ i ∈ Finset.range N, 1168 * ((if Nat.gcd (i + 1) q == 1 then invSqrtZ (i + 1) else 0 : ℕ) : ℝ) / SR) / SR =
      ∑ i ∈ Finset.range N, (9 + 1168 * ((if Nat.gcd (i + 1) q == 1 then invSqrtZ (i + 1) else 0 : ℕ) : ℝ) / SR) / SR := by
    symm
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hrhs]
  refine Finset.sum_le_sum fun i hi => ?_
  have hiN : i < N := Finset.mem_range.mp hi
  set k := i + 1
  set r := k % q
  have hrq : r < q := Nat.mod_lt k (NeZero.pos q)
  have hχ_mod : χ (k : ZMod q) = χ (r : ZMod q) := by
    congr 1; exact (ZMod.natCast_eq_natCast_iff k r q).mpr (Nat.mod_modEq k q).symm
  have htab_r := htab r hrq
  have hcb_r := htab_all r hrq
  by_cases hcop : Nat.Coprime k q
  · have hcop_b : (Nat.gcd k q == 1) = true := beq_iff_eq.mpr hcop
    simp only [hcop_b, ↓reduceIte]
    by_cases hz : (tabGet tab r).1 == 0 && (tabGet tab r).2 == 0
    · have hterm0 : termZ i = (0, 0) := by dsimp only [termZ]; change (if (tabGet tab r).1 == 0 && (tabGet tab r).2 == 0 then (0, 0) else _) = _; rw [if_pos hz]
      rw [hterm0]; simp only [Int.cast_zero, Complex.ofReal_zero, zero_div, zero_mul, add_zero, zero_sub, norm_neg, norm_mul]
      rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hz
      rw [hz.1, hz.2] at htab_r; simp only [Int.cast_zero, zero_div, zero_sub, abs_neg] at htab_r
      rw [hχ_mod]
      have hnorm_χ : ‖χ (r : ZMod q)‖ ≤ 2 / SR := by
        have := Complex.norm_le_abs_re_add_abs_im (χ (r : ZMod q)); linarith
      have hcpow_norm : ‖(k : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I))‖ ≤ 1 := by
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        rw [show (k : ℂ) = ((k : ℝ) : ℂ) from (Complex.ofReal_natCast k).symm,
          Complex.norm_cpow_eq_rpow_re_of_pos hk0]
        have hre : (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow]
        exact inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ k)))
      have hprod := mul_le_mul hcpow_norm hnorm_χ (norm_nonneg _) (by norm_num)
      have hnn : 0 ≤ 1168 * ((invSqrtZ k : ℕ) : ℝ) / SR := by positivity
      linarith
    · have hterm_nz : termZ i = evalTermZ k (tabGet tab r).1 (tabGet tab r).2 tZ := by
        dsimp only [termZ]; change (if (tabGet tab r).1 == 0 && (tabGet tab r).2 == 0 then (0, 0) else _) = _; rw [if_neg hz]
      rw [hterm_nz, hχ_mod]
      have hspec := evalTermZ_spec_mid (k := k) (by omega) (by omega) (ε := 1) (by norm_num)
        htab_r.1 htab_r.2 hcb_r.1 hcb_r.2 htZ_abs
      dsimp only at hspec
      refine hspec.trans (div_le_div_of_nonneg_right ?_ hSR0.le)
      linarith
  · have hcop_b : (Nat.gcd k q == 1) = false := beq_false_of_ne hcop
    simp only [hcop_b, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div, mul_zero, add_zero]
    have hnc_r : ¬ Nat.Coprime r q := by
      intro hc; apply hcop
      rw [Nat.Coprime] at hc ⊢
      have : Nat.gcd k q = Nat.gcd (k % q) q := by rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [this]; exact hc
    have hzr := hnoncop_zero r (List.mem_range.mpr hrq)
    have hgcd_ne : Nat.gcd r q ≠ 1 := hnc_r
    simp only [hgcd_ne, ↓reduceIte] at hzr
    have hterm0 : termZ i = (0, 0) := by
      dsimp only [termZ]
      change (if (tabGet tab r).1 == 0 && (tabGet tab r).2 == 0 then (0, 0) else _) = _
      rw [if_pos hzr]
    have hχ0 : χ (k : ZMod q) = 0 := by
      simpa using (χ.apply_eq_zero_iff (k : ℤ)).2 (fun h => hcop (Nat.isCoprime_iff_coprime.mp h))
    rw [hterm0, hχ0]
    simp only [Int.cast_zero, Complex.ofReal_zero, zero_div, zero_mul, add_zero, mul_zero, sub_zero, norm_zero]
    positivity

set_option maxHeartbeats 500000 in
private lemma certBox_mean_err {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true)
    (tZ : ℤ) (htZ_abs : |tZ| ≤ 8 * S) :
    let mu := meanZ tab q
    let t₀ : ℝ := (tZ : ℝ) / SR
    let pm := evalTermZ N mu.1 mu.2 tZ
    ‖((pm.1 : ℝ) / SR + ((pm.2 : ℝ) / SR) * Complex.I) -
      (N : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * charMean χ‖ ≤
      (1171 + 1168 * ((invSqrtZ N : ℕ) : ℝ) / SR + 20 * (q : ℝ)) / SR := by
  intro mu t₀ pm
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hN1⟩, hN70⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hmu_bnd⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hmu := meanZ_spec χ tab htab
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hmu1 : |(mu.1 : ℝ) / SR - (charMean χ).re| ≤ (4 * (q : ℝ)) / SR :=
    hmu.1.trans (div_le_div_of_nonneg_right (by push_cast; linarith) hSR0.le)
  have hmu2 : |(mu.2 : ℝ) / SR - (charMean χ).im| ≤ (4 * (q : ℝ)) / SR :=
    hmu.2.trans (div_le_div_of_nonneg_right (by push_cast; linarith) hSR0.le)
  have hspec := evalTermZ_spec_mid20 (k := N) hN1 hN70 (ε := 4 * (q : ℝ)) (by positivity)
    hmu1 hmu2 hmu_bnd.1 hmu_bnd.2 htZ_abs
  dsimp only [pm] at hspec ⊢
  have hwN_le1 : ((invSqrtZ N : ℕ) : ℝ) / SR ≤ 1 := by
    have h1 := (invSqrtZ_spec hN1).1
    have h2 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hN1)
    exact h1.trans ((div_le_one (by linarith)).mpr h2)
  have hwN_nn : 0 ≤ ((invSqrtZ N : ℕ) : ℝ) / SR := by positivity
  refine hspec.trans (div_le_div_of_nonneg_right ?_ hSR0.le)
  nlinarith

private lemma certBox_shift_dir {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (t₀ : ℝ) :
    dirichletApprox χ N t₀ =
      (∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * χ ((i + 1 : ℕ) : ZMod q)) +
      (N : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * charMean χ := by
  unfold dirichletApprox; congr 1
  · refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro i hi; exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Nat.sub_add_cancel hk.1]
  · ring

set_option maxHeartbeats 500000 in
private lemma certBox_approx_err {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true)
    (tZ : ℤ) (htZ_abs : |tZ| ≤ 8 * S) :
    let mu := meanZ tab q
    let errZ : ℕ := 9 * (N + 1) + (1168 * sumInvSqrtZ20 q N) / SN + 20 * q + 1164
    let t₀ : ℝ := (tZ : ℝ) / SR
    let v := evalApproxZ tab q N tZ
    ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I) - dirichletApprox χ N t₀‖ ≤ (errZ : ℝ) / SR := by
  intro mu errZ t₀ v
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  let termZ : ℕ → ℤ × ℤ := fun i =>
    let k := i + 1
    let u := tabGet tab (k % q)
    if u.1 == 0 && u.2 == 0 then (0, 0) else evalTermZ k u.1 u.2 tZ
  have hfold_v : ((List.range N).foldl (fun acc i =>
      let k := i + 1
      let u := tabGet tab (k % q)
      if u.1 == 0 && u.2 == 0 then acc
      else let p := evalTermZ k u.1 u.2 tZ; (acc.1 + p.1, acc.2 + p.2)) (0, 0)) =
      (∑ i ∈ Finset.range N, (termZ i).1, ∑ i ∈ Finset.range N, (termZ i).2) := by
    have hstep : (List.range N).foldl (fun acc i =>
        let k := i + 1
        let u := tabGet tab (k % q)
        if u.1 == 0 && u.2 == 0 then acc
        else let p := evalTermZ k u.1 u.2 tZ; (acc.1 + p.1, acc.2 + p.2)) (0, 0) =
        (List.range N).foldl (fun acc i => (acc.1 + (termZ i).1, acc.2 + (termZ i).2)) (0, 0) := by
      congr 1; funext acc i; dsimp only [termZ]
      split_ifs
      · exact Prod.ext (by simp) (by simp)
      · rfl
    rw [hstep, foldl_pair_add]
    simp [list_sum_range_eq_finset]
  let pm := evalTermZ N mu.1 mu.2 tZ
  have hv_eq : ((v.1 : ℝ) / SR : ℂ) + ((v.2 : ℝ) / SR : ℂ) * Complex.I =
      (∑ i ∈ Finset.range N, ((((termZ i).1 : ℝ) / SR : ℂ) + (((termZ i).2 : ℝ) / SR : ℂ) * Complex.I)) +
      (((pm.1 : ℝ) / SR : ℂ) + ((pm.2 : ℝ) / SR : ℂ) * Complex.I) := by
    dsimp only [v, evalApproxZ]; rw [hfold_v]; dsimp only [pm, mu]
    push_cast
    rw [add_div, add_div, Finset.sum_div, Finset.sum_div, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    ring
  have hshift_dir := certBox_shift_dir χ N t₀
  rw [hv_eq, hshift_dir]
  rw [show (∑ i ∈ Finset.range N, ((((termZ i).1 : ℝ) / SR : ℂ) + (((termZ i).2 : ℝ) / SR : ℂ) * Complex.I)) +
        (((pm.1 : ℝ) / SR : ℂ) + ((pm.2 : ℝ) / SR : ℂ) * Complex.I) -
        ((∑ i ∈ Finset.range N, ((i + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * χ ((i + 1 : ℕ) : ZMod q)) +
        (N : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * charMean χ) =
      (∑ i ∈ Finset.range N,
        (((((termZ i).1 : ℝ) / SR : ℂ) + (((termZ i).2 : ℝ) / SR : ℂ) * Complex.I) -
          ((i + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * χ ((i + 1 : ℕ) : ZMod q))) +
      ((((pm.1 : ℝ) / SR : ℂ) + ((pm.2 : ℝ) / SR : ℂ) * Complex.I) -
        (N : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * charMean χ) by rw [Finset.sum_sub_distrib]; ring]
  refine (norm_add_le _ _).trans ?_
  have hsum_err : ‖∑ i ∈ Finset.range N,
      ((((termZ i).1 : ℝ) / SR + (((termZ i).2 : ℝ) / SR) * Complex.I) -
        ((i + 1 : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * χ ((i + 1 : ℕ) : ZMod q))‖ ≤
      (9 * (N : ℝ) + 1168 * (((List.range N).foldl (fun acc i =>
        let k := i + 1; if Nat.gcd k q == 1 then acc + invSqrtZ k else acc) 0 : ℕ) : ℝ) / SR) / SR :=
    certBox_sum_err hχ aZ bZ N K tab htab hcert tZ htZ_abs
  have hmean_err : ‖((pm.1 : ℝ) / SR + ((pm.2 : ℝ) / SR) * Complex.I) -
      (N : ℂ) ^ (-((1 / 2 : ℂ) + (t₀ : ℂ) * Complex.I)) * charMean χ‖ ≤
      (1171 + 1168 * ((invSqrtZ N : ℕ) : ℝ) / SR + 20 * (q : ℝ)) / SR :=
    certBox_mean_err hχ aZ bZ N K tab htab hcert tZ htZ_abs
  have hsum_inv_div : 1168 * ((sumInvSqrtZ20 q N : ℕ) : ℝ) / SR ≤
      (((1168 * sumInvSqrtZ20 q N) / SN + 1 : ℕ) : ℝ) := by
    have hdiv : 1168 * sumInvSqrtZ20 q N ≤ ((1168 * sumInvSqrtZ20 q N) / SN + 1) * SN := by
      have := Nat.div_add_mod (1168 * sumInvSqrtZ20 q N) SN
      have := Nat.mod_lt (1168 * sumInvSqrtZ20 q N) (by decide : 0 < SN)
      nlinarith
    have hR : ((1168 * sumInvSqrtZ20 q N : ℕ) : ℝ) ≤ ((((1168 * sumInvSqrtZ20 q N) / SN + 1) * SN : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    push_cast at hR ⊢; dsimp [SN, SR] at hR ⊢
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1000000)]; linarith
  have hcomb : (9 * (N : ℝ) + 1168 * (((List.range N).foldl (fun acc i =>
        let k := i + 1; if Nat.gcd k q == 1 then acc + invSqrtZ k else acc) 0 : ℕ) : ℝ) / SR) / SR +
      (1171 + 1168 * ((invSqrtZ N : ℕ) : ℝ) / SR + 20 * (q : ℝ)) / SR =
      (9 * ((N + 1 : ℕ) : ℝ) + 1168 * ((sumInvSqrtZ20 q N : ℕ) : ℝ) / SR + 20 * (q : ℝ) + 1162) / SR := by
    unfold sumInvSqrtZ20; push_cast; ring
  have hfin : (9 * ((N + 1 : ℕ) : ℝ) + 1168 * ((sumInvSqrtZ20 q N : ℕ) : ℝ) / SR + 20 * (q : ℝ) + 1162) / SR ≤
      (errZ : ℝ) / SR := by
    refine div_le_div_of_nonneg_right ?_ hSR0.le
    dsimp only [errZ]; push_cast at hsum_inv_div ⊢; linarith
  linarith

set_option maxHeartbeats 500000 in
private lemma certBox_grid_norm {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true)
    (j : ℕ) (hjK : j < K) :
    let width : ℕ := (bZ - aZ).toNat
    let hZ : ℕ := width / (2 * K)
    let mu := meanZ tab q
    let muNormZ := normUpZ mu.1 mu.2 + 4 * q
    let M2Z := maxSecondZ tab q + 6 * q * q
    let lipZ := lipBoundZ q N muNormZ
    let TmaxZ : ℕ := max aZ.natAbs bZ.natAbs
    let s0Z : ℕ := Nat.sqrt (250000000000 + TmaxZ * TmaxZ) + 1
    let s1Z : ℕ := Nat.sqrt (2250000000000 + TmaxZ * TmaxZ) + 1
    let sProdZ : ℕ := (s0Z * s1Z) / SN + 1
    let tailZ : ℕ := (2 * sProdZ * M2Z * (invSqrtZ N + 1)) / (3 * N * SN * SN) + 1
    let errZ : ℕ := 9 * (N + 1) + (1168 * sumInvSqrtZ20 q N) / SN + 20 * q + 1164
    let lipErrZ : ℕ := (lipZ * hZ) / SN + 1
    let threshZ : ℤ := ((lipErrZ + tailZ + errZ : ℕ) : ℤ)
    let tZ : ℤ := aZ + (2 * (j : ℤ) + 1) * (hZ : ℤ)
    let v := evalApproxZ tab q N tZ
    (threshZ : ℝ) / SR < ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I)‖ := by
  intro width hZ mu muNormZ M2Z lipZ TmaxZ s0Z s1Z sProdZ tailZ errZ lipErrZ threshZ tZ v
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hgrid⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hgrid_j := checkBoxGridAux_spec tab q N aZ (hZ : ℤ) (threshZ * threshZ) K hgrid j hjK
  have hsqR : ((threshZ : ℝ)) ^ 2 < (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 := by
    have : ((threshZ * threshZ : ℤ) : ℝ) < ((v.1 * v.1 + v.2 * v.2 : ℤ) : ℝ) := by exact_mod_cast hgrid_j
    push_cast at this; linarith
  have htz_nn : (0 : ℝ) ≤ (threshZ : ℝ) / SR := by dsimp [threshZ]; positivity
  set vz : ℂ := (v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : vz.re = (v.1 : ℝ) / SR := by simp [vz]
  have him : vz.im = (v.2 : ℝ) / SR := by simp [vz]
  rw [hre, him, Real.lt_sqrt htz_nn]
  have h1 : (v.1 : ℝ) / SR * ((v.1 : ℝ) / SR) + (v.2 : ℝ) / SR * ((v.2 : ℝ) / SR) =
      ((v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2) / SR ^ 2 := by ring
  rw [h1, div_pow]
  exact div_lt_div_of_pos_right hsqR (by positivity)

set_option maxHeartbeats 500000 in
theorem LFunction_ne_zero_of_certCheckBox20 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (aZ bZ : ℤ) (N K : ℕ) (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (hcert : certCheckBox20 aZ bZ q N K tab = true) :
    ∀ t : ℝ, (aZ : ℝ) / SR ≤ t → t ≤ (bZ : ℝ) / SR →
      DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hc := hcert
  unfold certCheckBox20 at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hN1⟩, _⟩, hNdvd_mod⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hc
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  have hdvd : q ∣ N := Nat.dvd_of_mod_eq_zero hNdvd_mod
  let width : ℕ := (bZ - aZ).toNat
  let hZ : ℕ := width / (2 * K)
  let mu := meanZ tab q
  let muNormZ := normUpZ mu.1 mu.2 + 4 * q
  let M2Z := maxSecondZ tab q + 6 * q * q
  let lipZ := lipBoundZ q N muNormZ
  let TmaxZ : ℕ := max aZ.natAbs bZ.natAbs
  let s0Z : ℕ := Nat.sqrt (250000000000 + TmaxZ * TmaxZ) + 1
  let s1Z : ℕ := Nat.sqrt (2250000000000 + TmaxZ * TmaxZ) + 1
  let sProdZ : ℕ := (s0Z * s1Z) / SN + 1
  let tailZ : ℕ := (2 * sProdZ * M2Z * (invSqrtZ N + 1)) / (3 * N * SN * SN) + 1
  let errZ : ℕ := 9 * (N + 1) + (1168 * sumInvSqrtZ20 q N) / SN + 20 * q + 1164
  let lipErrZ : ℕ := (lipZ * hZ) / SN + 1
  let threshZ : ℤ := ((lipErrZ + tailZ + errZ : ℕ) : ℤ)
  have hmu_norm : ‖charMean χ‖ ≤ (muNormZ : ℝ) / SR :=
    certBox_mu_norm hχ aZ bZ N K tab htab hcert
  have hM₂ : ∀ m : ℕ, ‖charSecondSum χ m‖ ≤ (M2Z : ℝ) / SR :=
    certBox_M2 hχ aZ bZ N K tab htab hcert
  have hL : (∑ k ∈ Finset.Icc 1 N, ‖χ (k : ZMod q)‖ * (Real.log (k : ℝ) / Real.sqrt (k : ℝ))) +
      ‖charMean χ‖ * (Real.log (N : ℝ) / Real.sqrt (N : ℝ)) ≤ (lipZ : ℝ) / SR :=
    certBox_lip hχ aZ bZ N K tab htab hcert hmu_norm
  set Tmax : ℝ := (TmaxZ : ℝ) / SR
  have htail_le : Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
      ((3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) ≤ (tailZ : ℝ) / SR :=
    certBox_tail hχ aZ bZ N K tab htab hcert
  have hlipErr : ((lipZ : ℝ) / SR) * ((hZ : ℝ) / SR) ≤ (lipErrZ : ℝ) / SR :=
    certBox_lipErr hχ aZ bZ N K tab htab hcert
  intro t hta htb
  obtain ⟨j, hjK, htZ_abs', ht_Tmax', hdist'⟩ := certBox_cell hχ aZ bZ N K tab htab hcert t hta htb
  let tZ : ℤ := aZ + (2 * (j : ℤ) + 1) * (hZ : ℤ)
  have htZ_abs : |tZ| ≤ 8 * S := htZ_abs'
  have ht_Tmax : |t| ≤ Tmax := ht_Tmax'
  set t₀ : ℝ := (tZ : ℝ) / SR
  have hdist : |t - t₀| ≤ (hZ : ℝ) / SR := hdist'
  set v := evalApproxZ tab q N tZ
  have hv_err : ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I) - dirichletApprox χ N t₀‖ ≤ (errZ : ℝ) / SR :=
    certBox_approx_err hχ aZ bZ N K tab htab hcert tZ htZ_abs
  have hnorm_v : (threshZ : ℝ) / SR < ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I)‖ :=
    certBox_grid_norm hχ aZ bZ N K tab htab hcert j hjK
  have htri_dir : ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I)‖ - (errZ : ℝ) / SR ≤
      ‖dirichletApprox χ N t₀‖ := by
    have h2 : ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I)‖ ≤
        ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I) - dirichletApprox χ N t₀‖ + ‖dirichletApprox χ N t₀‖ := by
      calc ‖((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I)‖
          = ‖(((v.1 : ℝ) / SR + ((v.2 : ℝ) / SR) * Complex.I) - dirichletApprox χ N t₀) + dirichletApprox χ N t₀‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith
  have hgt : ((lipZ : ℝ) / SR) * ((hZ : ℝ) / SR) +
      Real.sqrt (1 / 4 + Tmax ^ 2) * Real.sqrt (9 / 4 + Tmax ^ 2) * ((M2Z : ℝ) / SR) /
        ((3 / 2 : ℝ) * (N : ℝ) ^ (3 / 2 : ℝ)) < ‖dirichletApprox χ N t₀‖ := by
    have htz_eq : (threshZ : ℝ) / SR = (lipErrZ : ℝ) / SR + (tailZ : ℝ) / SR + (errZ : ℝ) / SR := by
      dsimp [threshZ]; push_cast; ring
    linarith
  exact LFunction_ne_zero_of_approx_gt hχ hN1 hdvd hM₂ hL ht_Tmax hdist hgt

theorem LFunction_ne_zero_of_certCheckBoxes20 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    (tab : List (ℤ × ℤ))
    (htab : ∀ r < q, |((tabGet tab r).1 : ℝ) / SR - (χ (r : ZMod q)).re| ≤ 1 / SR ∧
                     |((tabGet tab r).2 : ℝ) / SR - (χ (r : ZMod q)).im| ≤ 1 / SR)
    (boxes : List (ℤ × ℤ × ℕ × ℕ)) :
    ∀ aZ bZ : ℤ, certCheckBoxes20 q tab aZ bZ boxes = true →
      ∀ t : ℝ, (aZ : ℝ) / SR ≤ t → t ≤ (bZ : ℝ) / SR →
        DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  have hSR0 : (0 : ℝ) < SR := by norm_num [SR]
  induction boxes with
  | nil => intro aZ bZ h; simp [certCheckBoxes20] at h
  | cons hd tl ih =>
    intro aZ bZ h t hta htb
    rcases hd with ⟨xZ, yZ, N, K⟩
    cases tl with
    | nil =>
      unfold certCheckBoxes20 at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hxa, hby⟩, hbox⟩ := h
      have hxR : (xZ : ℝ) / SR ≤ t :=
        (div_le_div_of_nonneg_right (by exact_mod_cast hxa) hSR0.le).trans hta
      have hyR : t ≤ (yZ : ℝ) / SR :=
        htb.trans (div_le_div_of_nonneg_right (by exact_mod_cast hby) hSR0.le)
      exact LFunction_ne_zero_of_certCheckBox20 hχ xZ yZ N K tab htab hbox t hxR hyR
    | cons hd2 tl2 =>
      unfold certCheckBoxes20 at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hxa, hbox⟩, hrest⟩ := h
      by_cases hle : t ≤ (yZ : ℝ) / SR
      · have hxR : (xZ : ℝ) / SR ≤ t :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hxa) hSR0.le).trans hta
        exact LFunction_ne_zero_of_certCheckBox20 hχ xZ yZ N K tab htab hbox t hxR hle
      · exact ih yZ bZ hrest t (le_of_not_ge hle) htb


end LowHeightCert20
end

section
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenSharpTail

open Real Complex Finset ArithmeticFunction MeasureTheory
open Conjectures.Goldbach.GmUnsmoothPsiApAux

def zeroTailPart2 (d:ℕ) (T₀ U Nlo:ℝ):ℝ := (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀-Nlo/T₀
lemma integral_nUpper_div_sq_from_T0 (d:ℕ) (hd:1≤d) {T₀ U:ℝ} (hT₀:2≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,nUpper d v/v^2 ≤ (1/π)*(Real.log ((d:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + (0.35*Real.log (d:ℝ)+6.5)/T₀+0.35*(1+Real.log T₀)/T₀:=by
 have hd0:(0:ℝ)<(d:ℝ):=by exact_mod_cast hd
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log ((d:ℝ)/(2*π*rexp 1));let c1:=0.35*Real.log (d:ℝ)+6.5;have hsplit:∀ v∈Set.Icc T₀ U,nUpper d v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log ((d:ℝ)*v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show (d:ℝ)*v/(2*π*rexp 1) = ((d:ℝ)/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  have hlog2:Real.log ((d:ℝ)*v)=Real.log (d:ℝ)+Real.log v := Real.log_mul hd0.ne' hv0.ne';unfold nUpper;rw[hlog1,hlog2];dsimp [c0,c1];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>c1*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.35*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,nUpper d v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + c1*(1/v^2)+0.35*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hc1_nn:0≤c1:=by
  dsimp [c1];linarith[Real.log_nonneg (by exact_mod_cast hd:(1:ℝ)≤(d:ℝ))]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤c1/U:=div_nonneg hc1_nn hUpos.le;have ht2:0≤0.35*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + c1*(1/T₀-1/U)+0.35*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + c1/U+0.35*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + c1/T₀+0.35*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0,c1] at halg ht1 ht2 ⊢;linarith
lemma zero_sum_tail_above_T0 {q d:ℕ} [NeZero q] (hq:2≤q) (hqd:q≤d) (χ:DirichletCharacter ℂ q) (hχ:χ.IsPrimitive) {T₀ U T Cm Ct Nlo:ℝ} (hT₀:2≤T₀) (hT₀U:T₀≤U) (hU6:6≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧DirichletCharacter.LFunction χ s=0) (hNlo:Nlo≤∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T₀),(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ) ≤ Cm*zeroTailPart2 d T₀ U Nlo+Ct*(zeroSumPart3 d U+U^2*nUpper d T/T^3):=by
 have hd1:1≤d:=by omega
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have hU2:2≤U:=hT₀.trans hT₀U;have hT2:2≤T:=hU2.trans hUT;have hqdR:(q:ℝ)≤(d:ℝ):=by exact_mod_cast hqd
 have hnUpper_mono:∀ {v:ℝ},2≤v→nUpper q v≤nUpper d v:=by
  intro v hv;unfold nUpper;have hv0:0<v:=by linarith
  have hq0:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
  have h1:Real.log ((q:ℝ)*v/(2*π*rexp 1)) ≤ Real.log ((d:ℝ)*v/(2*π*rexp 1)):=by
   refine Real.log_le_log (by positivity) ?_;gcongr
  have h2:Real.log ((q:ℝ)*v)≤Real.log ((d:ℝ)*v) := Real.log_le_log (by positivity) (by gcongr)
  nlinarith[div_nonneg hv0.le Real.pi_pos.le]
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},2≤v→v≤T→Nle v≤nUpper d v:=fun hv2 hvT =>
  (zeroCount_le_nUpper χ hχ Z hZ hv2 hvT).trans (hnUpper_mono hv2)
 let Z1:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Z2:=Z.filter (fun ρ=>T₀ < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart_hi:Z.filter (fun ρ=>T₀ < |ρ.im|)=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·rintro ⟨hρ,hgt⟩
   have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,hgt,_⟩ | ⟨hρ,hgt,_⟩)
   ·exact ⟨hρ,hgt⟩
   ·exact ⟨hρ,lt_of_le_of_lt hT₀U hgt⟩
 have hd12:Disjoint Z1 Z2:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Z1,Z2,Finset.mem_filter] at h1 h2;linarith
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hsum_split:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ=(∑ ρ∈Z2,w ρ)+(∑ ρ∈Z3,w ρ):=by
  rw[hpart_hi,Finset.sum_union hd23]
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U-Nle T₀:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤U)=Z1 ∪ Z2:=by
   ext ρ;simp only[Z1,Z2,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hU'⟩
    rcases le_or_gt |ρ.im| T₀ with h1 | h1
    ·exact Or.inl ⟨hρ,h1⟩
    ·exact Or.inr ⟨hρ,h1,hU'⟩
   ·rintro (⟨hρ,h1⟩ | ⟨hρ,_,hU'⟩)
    ·exact ⟨hρ,h1.trans hT₀U⟩
    ·exact ⟨hρ,hU'⟩
  have hnu:Nle U=Nle T₀+∑ ρ∈Z2,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ=_
   rw[hu,Finset.sum_union hd12]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc T₀ U):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) T₀ U hT₀U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle T₀)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z1,Z2] at hρ ⊢;rcases hρ with ⟨hρZ,h1⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,h1.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint Z1 (Z2.filter (fun ρ=>|ρ.im|<v)) := Disjoint.mono_right (Finset.filter_subset _ _) hd12
     have hsum_le:Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle T₀+∑ ρ∈Z2.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z1 ∪ Z2.filter (fun ρ=>|ρ.im|<v),m ρ:=(Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hT₀.trans hv.1) (hv.2.trans hUT)])
  rw[hZ2_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hZ3_sum:∑ ρ∈Z3,m ρ=Nle T-Nle U:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤T)=Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3:=by
   ext ρ;simp only[Z3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hT'⟩
    rcases le_or_gt |ρ.im| U with hU' | hU'
    ·exact Or.inl ⟨hρ,hU'⟩
    ·exact Or.inr ⟨hρ,hU',hT'⟩
   ·rintro (⟨hρ,hU'⟩ | ⟨hρ,_,hT'⟩)
    ·exact ⟨hρ,hU'.trans hUT⟩
    ·exact ⟨hρ,hT'⟩
  have hd_UT:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) Z3:=by
   rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Z3,Finset.mem_filter] at h1 h3;linarith
  have hnt:Nle T=Nle U+∑ ρ∈Z3,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_
   rw[hu,Finset.sum_union hd_UT]
  linarith
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv=>by
   have hv0:v≠0:=by linarith[hv.1]
   exact (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0)).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(nUpper d v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>nUpper d v-Nle U)
    ((nUpper_continuousOn d hd1 (by linarith)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v) ⊆ Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z3] at hρ ⊢;rcases hρ with ⟨hρZ,hU'⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,hU'.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) (Z3.filter (fun ρ=>|ρ.im|<v)):=by
      rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Finset.mem_filter,Z3] at h1 h3;linarith
     have hsum_le:Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v),m ρ := (Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (hU2.trans hv.1) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI2_int:∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2) = (∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U):=by
  have hcont2:ContinuousOn (fun v:ℝ=>nUpper d v/v^2) (Set.Icc T₀ U) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hc_cont2:ContinuousOn (fun v:ℝ=>Nle T₀/v^2) (Set.Icc T₀ U) := continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))
  have hfun:∀ v,(nUpper d v-Nle T₀)*(1/v^2)=nUpper d v/v^2-Nle T₀/v^2:=fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub (hcont2.intervalIntegrable_of_Icc hT₀U) (hc_cont2.intervalIntegrable_of_Icc hT₀U)];have hconst:∫ v in T₀..U,Nle T₀/v^2=Nle T₀*(1/T₀-1/U):=by
   simp_rw [div_eq_mul_inv,intervalIntegral.integral_const_mul,← one_div];rw[← inv_sub_inv_eq_integral hT₀pos hT₀U];ring
  rw[hconst]
 have hI3_int:∫ v in U..T,(nUpper d v-Nle U)*(3/v^4) = 3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3):=by
  have hcont4:ContinuousOn (fun v:ℝ=>nUpper d v/v^4) (Set.Icc U T) := (nUpper_continuousOn d hd1 (by linarith)).div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4))
  have hc_cont4:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>ne_of_gt (pow_pos (by linarith[hv.1]) 4)))
  have hfun:∀ v,(nUpper d v-Nle U)*(3/v^4)=3*(nUpper d v/v^4)-Nle U*(3/v^4) := fun v=>by ring
  simp_rw [hfun];rw[intervalIntegral.integral_sub ((hcont4.intervalIntegrable_of_Icc hUT).const_mul 3) (hc_cont4.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, ← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hn_sq:=integral_nUpper_div_sq_from_T0 d hd1 hT₀ hT₀U;have hn_quart:=integral_nUpper_div_quart d (hq.trans hqd) hU6 hUT;have hNU:0≤Nle U:=Finset.sum_nonneg fun _ _=>hm_nn _
 have hNT:Nle T≤nUpper d T:=hNle_ub hT2 le_rfl;have hcomb:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3):=by
  have hsplit_bnd:∑ ρ∈Z.filter (fun ρ=>T₀ < |ρ.im|),w ρ ≤ Cm*((Nle U-Nle T₀)/U+∫ v in T₀..U,(nUpper d v-Nle T₀)*(1/v^2)) + Ct*(U^2*((Nle T-Nle U)/T^3 + ∫ v in U..T,(nUpper d v-Nle U)*(3/v^4))):=by
   rw[hsum_split];exact add_le_add hZ2 hZ3
  have hNu_drop:Cm*(Nle U/U)-Ct*(Nle U/U)≤0:=by
   have:0≤Nle U/U:=div_nonneg hNU hUpos.le;nlinarith only[this,hCmCt]
  have hId : Cm*((Nle U-Nle T₀)/U+((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀*(1/T₀-1/U))) + Ct*(U^2*((Nle T-Nle U)/T^3 + (3*(∫ v in U..T,nUpper d v/v^4)-Nle U*(1/U^3-1/T^3)))) = Cm*((∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀) + Ct*(3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3) + (Cm*(Nle U/U)-Ct*(Nle U/U)):=by
   field_simp[hT₀pos.ne',hUpos.ne',hTpos.ne'];ring
  rw[hI2_int,hI3_int] at hsplit_bnd;linarith only[hsplit_bnd,hNu_drop,hId]
 have hNlo_div:Nlo/T₀≤Nle T₀/T₀:=div_le_div_of_nonneg_right hNlo hT₀pos.le;have hNT_div:U^2*Nle T/T^3≤U^2*nUpper d T/T^3:=by gcongr
 have hp2:(∫ v in T₀..U,nUpper d v/v^2)-Nle T₀/T₀≤zeroTailPart2 d T₀ U Nlo:=by
  dsimp [zeroTailPart2];linarith only[hn_sq,hNlo_div]
 have hp3:3*U^2*(∫ v in U..T,nUpper d v/v^4)+U^2*Nle T/T^3 ≤ zeroSumPart3 d U+U^2*nUpper d T/T^3:=by
  dsimp [zeroSumPart3];linarith only[hn_quart,hNT_div]
 exact hcomb.trans (add_le_add (mul_le_mul_of_nonneg_left hp2 hCm) (mul_le_mul_of_nonneg_left hp3 hCt))
theorem primitiveCharacter_smooth_split_bound (hGRH:GRHHyp) {q:ℕ} [NeZero q] (hq2:2≤q) (χq:DirichletCharacter ℂ q) (hχq:χq.IsPrimitive) {x y δ T₀ Nlo:ℝ} (hx:340000≤x) (hq_lt:(q:ℝ)<√x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) (hT₀:2≤T₀) (hT₀U:T₀≤2/δ) (hNlo:∀ Z:Finset ℂ, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) → Nlo≤∑ ρ∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χq) ρ:ℝ)) : ∃ Zlow:Finset ℂ, (∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧DirichletCharacter.LFunction χq s=0) ∧ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ (2/δ) Nlo + (1+δ^2/8)*(zeroSumPart3 q (2/δ)+(2/δ)^2*nUpper q (x^2)/(x^2)^3)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ)):=by
 classical
 have hsx_ge:(583:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hx0:0<x:=by linarith only[hx]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ18:δ≤1/18:=hδ_hi.trans (by rw[div_le_iff₀ (by positivity)];linarith only[hsx_ge])
 have hδ12:δ≤1/2:=hδ18.trans (by norm_num)
 have hU36:36≤2/δ:=by rw[le_div_iff₀ hδ0];nlinarith only[hsx_ge,hδ18]
 have hy_pos:0<y:=lt_of_lt_of_le (by positivity) hy_lo
 have hexp_neg:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
 have hy2:2≤y:=by
  have:17/18≤rexp (-δ):=by linarith only[hexp_neg,hδ18]
  nlinarith only[this,hy_lo,hx]
 let T:ℝ:=x^2;have hT2:2≤T:=by dsimp [T];nlinarith only[hx]
 obtain ⟨Z,hZ_mem,hZ_bnd⟩:=smoothed_explicit_sharp hGRH hq2 le_rfl χq hχq hy2 hδ0 hδ12 hT2;let U:=2/δ;have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ (Real.sqrt_pos.mpr hx0)).mp hδ_lo;linarith only[this]
 have hUT:U≤T:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  have hx_le_T:x≤T:=by dsimp [T];nlinarith only[hx]
  exact hU_le_sx.trans (hsx_le_x.trans hx_le_T)
 have hT₀T:T₀≤T:=hT₀U.trans hUT;let Zlow:=Z.filter (fun ρ=>|ρ.im|≤T₀)
 let Zhi:=Z.filter (fun ρ=>T₀ < |ρ.im|)
 have hZlow_mem:∀ s:ℂ,s∈Zlow↔0<s.re∧s.re<1∧|s.im|≤T₀∧χq.LFunction s=0:=by
  intro s;simp only[Zlow,Finset.mem_filter,hZ_mem];constructor
  ·rintro ⟨⟨h0,h1,_,hz⟩,hle⟩;exact ⟨h0,h1,hle,hz⟩
  ·rintro ⟨h0,h1,hle,hz⟩;exact ⟨⟨h0,h1,hle.trans hT₀T,hz⟩,hle⟩
 refine ⟨Zlow,hZlow_mem,?_⟩;have hZpart:Z=Zlow ∪ Zhi:=by
  ext ρ;simp only[Zlow,Zhi,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ;rcases le_or_gt |ρ.im| T₀ with h | h;exact Or.inl ⟨hρ,h⟩;exact Or.inr ⟨hρ,h⟩
  ·rintro (⟨hρ,_⟩ | ⟨hρ,_⟩)<;>exact hρ
 have hZdisj:Disjoint Zlow Zhi:=by
  rw[Finset.disjoint_left];intro ρ h1 h2;simp only[Zlow,Zhi,Finset.mem_filter] at h1 h2;linarith
 have hlog_y_ub:Real.log y+δ-1/8≤Real.log x+2*δ:=by
  have:Real.log y≤Real.log x+δ:=by
   calc Real.log y≤Real.log (x*rexp δ):=Real.log_le_log hy_pos hy_hi
    _=Real.log x+δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
  linarith only[this,hδ0]
 have hlow_ub:=zeroSum_bound_8 hq2;have hq_le_x:(q:ℝ)≤x:=by
  have hsx_le_x:√x≤x:=Real.sqrt_le_iff.mpr ⟨hx0.le,by nlinarith only[hx]⟩
  linarith only[hq_lt,hsx_le_x]
 have hgm_tail:=primitiveCharacter_gm_tail (by omega:1≤q) hx hq_le_x hδ0 hδ_lo hδ18 hy_pos hy_hi
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  rcases (hZ_mem ρ).mp hρ with ⟨h0,h1,_,hzero⟩;exact GoldbachR581.Triangular.re_eq_half_of_grh hGRH hχq h0 h1 hzero
 let term:ℂ→ℂ:=fun z=>((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z
 let w0:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=by
  intro ρ hρ;have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
 have hw2:∀ ρ∈Z,T₀ < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by
  intro ρ hρ hgt _;have hre:=hre_Z ρ hρ;have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).1;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt,hT₀]) hnorm
  dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/‖ρ‖)):=by ring
   _≤(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)*(1/|ρ.im|)):=by gcongr
   _=(1+δ^2/32)*((analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|):=by ring
 have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by
  intro ρ hρ hU' _;have hre:=hre_Z ρ hρ;have him:0 < |ρ.im|:=by linarith only[hU',hU36]
  have hm:=(mellinKernel_bound_half hδ0 hδ12 hre).2 him;have hnorm:|ρ.im|≤‖ρ‖:=Complex.abs_im_le_norm ρ;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
  have h_ub:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
   have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
   rw[h1];gcongr
  have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=hm.trans h_ub;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him hnorm;dsimp [w0]
  calc (analyticOrderNatAt χq.LFunction ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt χq.LFunction ρ:ℝ):=by ring
   _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt χq.LFunction ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
   _=(1+δ^2/8)*(U^2*(analyticOrderNatAt χq.LFunction ρ:ℝ)/|ρ.im|^3):=by ring
 have hCmCt:1+δ^2/32≤1+δ^2/8:=by linarith only[sq_nonneg δ]
 have htail:=zero_sum_tail_above_T0 hq2 le_rfl χq hχq hT₀ hT₀U (by linarith only[hU36]) hUT (by positivity) hCmCt Z hZ_mem (hNlo Zlow hZlow_mem) w0 hw2 hw3
 have hZhi_norm:‖∑ z∈Zhi,term z‖ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U Nlo + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q T/T^3)):=by
  calc ‖∑ z∈Zhi,term z‖ ≤ ∑ z∈Zhi,‖term z‖:=norm_sum_le _ _
   _=√y*∑ z∈Zhi,w0 z:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl fun ρ hρ=>hnorm_term ρ (Finset.mem_filter.mp hρ).1
   _≤_:=mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
 let S_prim:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q);have hZsum_eq:(∑ z∈Z,term z)=(∑ z∈Zlow,term z)+(∑ z∈Zhi,term z):=by
  rw[hZpart,Finset.sum_union hZdisj]
 have hmain_bnd:‖S_prim+∑ z∈Z,term z‖ ≤ (3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+5*(Real.log x+2*δ):=by
  linarith only[hZ_bnd,hgm_tail,hlow_ub,hlog_y_ub]
 calc ‖S_prim+∑ z∈Zlow,term z‖ = ‖(S_prim+∑ z∈Z,term z)-∑ z∈Zhi,term z‖:=by
         congr 1;rw[hZsum_eq];ring
  _≤‖S_prim+∑ z∈Z,term z‖+‖∑ z∈Zhi,term z‖:=norm_sub_le _ _
  _≤_:=by linarith only[hmain_bnd,hZhi_norm]
end ModSixteenSharpTail

end
end

section
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenZetaIBP

open Complex Real Finset Filter MeasureTheory Set Topology
open Conjectures.Goldbach.GmUnsmoothPsiApAux

lemma re_eq_half_of_rh_zero {hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0} {ρ:ℂ} (h0:0<ρ.re) (h1:ρ.re<1) (hz:riemannZeta ρ=0):ρ.re=1/2:=by
 have hle:ρ.re≤1/2:=by
  by_contra hgt;push Not at hgt;exact hRH ρ hgt (fun h=>by rw[h] at h1;norm_num at h1) hz
 have hge:1/2≤ρ.re:=by
  by_contra hlt;push Not at hlt;have hρ0:ρ≠0:=fun h=>by rw[h] at h0;norm_num at h0
  have h1ρ0:1-ρ≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.sub_re,Complex.one_re,Complex.zero_re] at this;linarith
  have h1ρ1:1-ρ≠1:=fun h=>hρ0 (by linear_combination -h)
  have hcomp0:completedRiemannZeta ρ=0:=by
   rw[riemannZeta_def_of_ne_zero hρ0,div_eq_zero_iff] at hz;exact hz.resolve_right (Gammaℝ_ne_zero_of_re_pos h0)
  have hcomp1:completedRiemannZeta (1-ρ)=0:=by
   rw[completedRiemannZeta_one_sub,hcomp0]
  have hz1:riemannZeta (1-ρ)=0:=by
   rw[riemannZeta_def_of_ne_zero h1ρ0,hcomp1,zero_div]
  have hre1:1/2<(1-ρ).re:=by simp only[Complex.sub_re,Complex.one_re];linarith
  exact hRH (1-ρ) hre1 h1ρ1 hz1
 linarith
def zetaNUpper (v:ℝ):ℝ := (v/π)*Real.log (v/(2*π*rexp 1))+0.4*Real.log v+11.75
def zetaTailPart2 (T₀ U:ℝ):ℝ := (1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log T₀) + (Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀
def zetaSumPart3 (U:ℝ):ℝ := (3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) + (11.75+0.4*(Real.log U+1/3))/U
lemma zetaNUpper_continuousOn {a:ℝ} (ha:0<a) : ContinuousOn zetaNUpper (Set.Ici a):=by
 intro v hv;have hv0:0<v:=lt_of_lt_of_le ha hv;have h1:ContinuousAt (fun x:ℝ=>x/π) v:=continuousAt_id.div_const _
 have h2:ContinuousAt (fun x:ℝ=>Real.log (x/(2*π*rexp 1))) v := (Real.continuousAt_log (by positivity)).comp (continuousAt_id.div_const _)
 have h3:ContinuousAt (fun x:ℝ=>0.4*Real.log x) v := continuousAt_const.mul (Real.continuousAt_log hv0.ne')
 exact ((h1.mul h2).add h3 |>.add continuousAt_const).continuousWithinAt
lemma zeta_sym_zeroCount_le {T v:ℝ} (hv3:3≤v) (hvT:v≤T) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) : (∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),(analyticOrderNatAt riemannZeta ρ:ℝ))≤zetaNUpper v:=by
 obtain ⟨Zv,hZv,hb⟩ := Conjectures.Goldbach.GmDirichletZeroCountAux.ZetaCaseQ1.zeta_zero_count (by linarith:(2:ℝ)≤v)
 have hfeq:Z.filter (fun ρ=>|ρ.im|≤v)=Zv:=by
  ext s;rw[Finset.mem_filter,hZ,hZv];constructor
  ·rintro ⟨⟨h1,h2,_,h4⟩,hsv⟩;exact ⟨h1,h2,hsv,h4⟩
  ·rintro ⟨h1,h2,hsv,h4⟩;exact ⟨⟨h1,h2,hsv.trans hvT,h4⟩,hsv⟩
 rw[hfeq];have h1:=(abs_sub_le_iff.mp hb).1;have hl:0≤Real.log v:=Real.log_nonneg (by linarith)
 push_cast at h1 ⊢;unfold zetaNUpper;linarith
lemma integral_zetaNUpper_div_sq {T₀ U:ℝ} (hT₀:3≤T₀) (hU:T₀≤U) : ∫ v in T₀..U,zetaNUpper v/v^2≤zetaTailPart2 T₀ U:=by
 have hT₀pos:0<T₀:=by linarith
 have hUpos:0<U:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc T₀ U,zetaNUpper v/v^2 = (c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have i1:IntervalIntegrable (fun v=>(c0/π)*(1/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i2:IntervalIntegrable (fun v=>(1/π)*(Real.log v/v)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div continuousOn_id (fun v hv=>ne_of_gt (by linarith[hv.1]))))
 have i3:IntervalIntegrable (fun v=>11.75*(1/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have i4:IntervalIntegrable (fun v=>0.4*(Real.log v/v^2)) volume T₀ U := ContinuousOn.intervalIntegrable_of_Icc hU (continuousOn_const.mul ((Real.continuousOn_log.mono (fun v hv=>ne_of_gt (by linarith[hv.1]))).div (continuousOn_id.pow 2) (fun v hv=>ne_of_gt (sq_pos_of_pos (by linarith[hv.1])))))
 have heq_int:∫ v in T₀..U,zetaNUpper v/v^2 = ∫ v in T₀..U,(c0/π)*(1/v)+(1/π)*(Real.log v/v) + 11.75*(1/v^2)+0.4*(Real.log v/v^2) := intervalIntegral.integral_congr (fun v hv=>by rw[Set.uIcc_of_le hU] at hv;exact hsplit v hv)
 rw[heq_int,intervalIntegral.integral_add ((i1.add i2).add i3) i4, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, integral_one_div T₀ U hT₀pos hU,integral_log_div T₀ U hT₀pos hU, ← inv_sub_inv_eq_integral hT₀pos hU,integral_log_div_sq T₀ U (by linarith) hU]
 have hlogU_nn:0≤1+Real.log U:=by linarith[Real.log_nonneg (by linarith:1≤U)]
 have ht1:0≤11.75/U:=by positivity
 have ht2:0≤0.4*((1+Real.log U)/U):=mul_nonneg (by norm_num) (div_nonneg hlogU_nn hUpos.le)
 unfold zetaTailPart2;have halg:(c0/π)*(Real.log U-Real.log T₀) + (1/π)*((Real.log U^2-Real.log T₀^2)/2) + 11.75*(1/T₀-1/U)+0.4*((1+Real.log T₀)/T₀-(1+Real.log U)/U) + 11.75/U+0.4*((1+Real.log U)/U) = (1/π)*(c0*(Real.log U-Real.log T₀)+(Real.log U^2-Real.log T₀^2)/2) + 11.75/T₀+0.4*(1+Real.log T₀)/T₀:=by ring
 dsimp [c0] at halg ⊢;linarith
lemma integral_zetaNUpper_div_quart {U T:ℝ} (hU:20≤U) (hUT:U≤T) : U^2*∫ v in U..T,zetaNUpper v*(3/v^4)≤zetaSumPart3 U:=by
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 let c0:=Real.log (1/(2*π*rexp 1));have hsplit:∀ v∈Set.Icc U T,zetaNUpper v*(3/v^4) = (3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4):=by
  intro v hv;have hv0:0<v:=by linarith[hv.1]
  have hlog1:Real.log (v/(2*π*rexp 1))=c0+Real.log v:=by
   rw[show v/(2*π*rexp 1)=(1/(2*π*rexp 1))*v by ring, Real.log_mul (by positivity) hv0.ne']
  unfold zetaNUpper;rw[hlog1];dsimp [c0];field_simp[hv0.ne'];ring
 have hI_v3:∫ v in U..T,(c0*(1/v^3)+Real.log v/v^3) = (c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2):=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((c0+Real.log v+1/2)/(2*v^2))) (f':=fun v:ℝ=>c0*(1/v^3)+Real.log v/v^3) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>c0+Real.log x+1/2) (1/v) v := (((Real.hasDerivAt_log hv0.ne').const_add c0).add_const (1/2:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>2*x^2) (4*v) v := ((hasDerivAt_pow 2 v).const_mul (2:ℝ)).congr_deriv (by ring)
    have hq:=(hd1.div hd2 (by positivity)).neg
    refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';have h1:ContinuousAt (fun x:ℝ=>c0*(1/x^3)) v := continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)
    have h2:ContinuousAt (fun x:ℝ=>Real.log x/x^3) v := (Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3
    exact (h1.add h2).continuousWithinAt)
  rw[hftc];ring
 have hI_logv4:∫ v in U..T,(3*Real.log v/v^4) = (Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3:=by
  have hftc:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun v:ℝ=>-((Real.log v+1/3)/v^3)) (f':=fun v:ℝ=>3*Real.log v/v^4) (a:=U) (b:=T) (fun v hv=>by
    rw[Set.uIcc_of_le hUT] at hv;have hv0:0<v:=by linarith[hv.1]
    have hd1:HasDerivAt (fun x:ℝ=>Real.log x+1/3) (1/v) v := ((Real.hasDerivAt_log hv0.ne').add_const (1/3:ℝ)).congr_deriv (by ring)
    have hd2:HasDerivAt (fun x:ℝ=>x^3) (3*v^2) v:=by
     simpa using hasDerivAt_pow 3 v
    have hq:=(hd1.div hd2 (pow_ne_zero 3 hv0.ne')).neg;refine hq.congr_deriv ?_;field_simp[hv0.ne'];ring)
   (ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
    have hv0:0<v:=by linarith[hv.1]
    exact ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne')).continuousWithinAt)
  rw[hftc];ring
 have i1:IntervalIntegrable (fun v=>(3/π)*(c0*(1/v^3)+Real.log v/v^3)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   have hv3:(id v)^3≠0:=pow_ne_zero 3 hv0.ne';exact (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 3) hv3)).add ((Real.continuousAt_log hv0.ne').div (continuousAt_id.pow 3) hv3))).continuousWithinAt
 have i2:IntervalIntegrable (fun v=>11.75*(3/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have i3:IntervalIntegrable (fun v=>0.4*(3*Real.log v/v^4)) volume U T := ContinuousOn.intervalIntegrable_of_Icc hUT fun v hv=>by
   have hv0:0<v:=by linarith[hv.1]
   exact (continuousAt_const.mul ((continuousAt_const.mul (Real.continuousAt_log hv0.ne')).div (continuousAt_id.pow 4) (pow_ne_zero 4 hv0.ne'))).continuousWithinAt
 have heq:∫ v in U..T,zetaNUpper v*(3/v^4) = (3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3):=by
  have hc:∫ v in U..T,zetaNUpper v*(3/v^4) = ∫ v in U..T,(3/π)*(c0*(1/v^3)+Real.log v/v^3) + 11.75*(3/v^4)+0.4*(3*Real.log v/v^4) := intervalIntegral.integral_congr fun v hv=>by rw[Set.uIcc_of_le hUT] at hv;exact hsplit v hv
  rw[hc,intervalIntegral.integral_add (i1.add i2) i3,intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul, hI_v3,← inv_cube_sub_inv_cube_eq_integral hUpos hUT,hI_logv4]
 rw[heq];have hc0T:0≤c0+Real.log T+1/2:=by
  have h2pie:2*π*rexp 1≤20:=by
   have hp:π<3.15:=Real.pi_lt_d2;have he:rexp 1<2.72:=by linarith[Real.exp_one_lt_d9]
   nlinarith[Real.pi_pos,Real.exp_pos 1]
  have hlogT:0≤Real.log (T/(2*π*rexp 1)) := Real.log_nonneg (by rw[one_le_div (by positivity)];linarith)
  have hlog_eq:Real.log (T/(2*π*rexp 1))=c0+Real.log T:=by
   rw[show T/(2*π*rexp 1)=(1/(2*π*rexp 1))*T by ring, Real.log_mul (by positivity) hTpos.ne']
  linarith
 have hlogT_nn:0≤Real.log T+1/3:=by linarith[Real.log_nonneg (by linarith:1≤T)]
 have hdrop1:0≤(3/π)*((c0+Real.log T+1/2)/(2*T^2)):=by positivity
 have hdrop2:0≤11.75*(1/T^3):=by positivity
 have hdrop3:0≤0.4*((Real.log T+1/3)/T^3):=by positivity
 have hle:(3/π)*((c0+Real.log U+1/2)/(2*U^2)-(c0+Real.log T+1/2)/(2*T^2)) + 11.75*(1/U^3-1/T^3) + 0.4*((Real.log U+1/3)/U^3-(Real.log T+1/3)/T^3) ≤ (3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3):=by linarith
 calc U^2*_ ≤ U^2*((3/π)*((c0+Real.log U+1/2)/(2*U^2)) + 11.75*(1/U^3)+0.4*((Real.log U+1/3)/U^3)) := mul_le_mul_of_nonneg_left hle (sq_nonneg U)
  _=zetaSumPart3 U:=by unfold zetaSumPart3;dsimp [c0];field_simp[hUpos.ne'];ring
set_option maxHeartbeats 400000 in
lemma zeta_zero_sum_above_14 (hRH:∀ s:ℂ,1/2<s.re→s≠1 → riemannZeta s≠0) {U T Cm Ct:ℝ} (hU20:20≤U) (hUT:U≤T) (hCm:0≤Cm) (hCmCt:Cm≤Ct) (Z:Finset ℂ) (hZ:∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤T∧riemannZeta s=0) (w:ℂ→ℝ) (hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w ρ≤Cm*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|)) (hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w ρ≤Ct*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3)) : (∑ ρ∈Z,w ρ) ≤ Cm*zetaTailPart2 14 U+Ct*(zetaSumPart3 U+U^2*zetaNUpper T/T^3):=by
 have h14U:(14:ℝ)≤U:=by linarith
 have hUpos:0<U:=by linarith
 have hTpos:0<T:=by linarith
 have h14_gt:∀ ρ∈Z,14 < |ρ.im|:=by
  intro ρ hρ;have hmem:=(hZ ρ).mp hρ;have hre:=re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2;by_contra hle;push Not at hle;have hρ_eq:ρ=(1/2:ℂ)+(ρ.im:ℂ)*Complex.I:=by
   apply Complex.ext<;>simp[hre]
  rw[hρ_eq] at hmem;exact ZetaLowHeightCert.riemannZeta_ne_zero_of_abs_im_le_14 hle hmem.2.2.2
 let m:ℂ→ℝ:=fun ρ=>(analyticOrderNatAt riemannZeta ρ:ℝ)
 let Nle:ℝ→ℝ:=fun v=>∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤v),m ρ
 have hm_nn:∀ ρ,0 ≤ m ρ:=fun _=>Nat.cast_nonneg _
 have hNle_ub:∀ {v:ℝ},3≤v→v≤T→Nle v≤zetaNUpper v:=fun hv3 hvT =>
  zeta_sym_zeroCount_le hv3 hvT Z hZ
 let Z2:=Z.filter (fun ρ=>14 < |ρ.im|∧|ρ.im|≤U)
 let Z3:=Z.filter (fun ρ=>U < |ρ.im|∧|ρ.im|≤T)
 have hpart:Z=Z2 ∪ Z3:=by
  ext ρ;simp only[Z2,Z3,Finset.mem_union,Finset.mem_filter];constructor
  ·intro hρ
   have hgt14:=h14_gt ρ hρ;have him:=((hZ ρ).mp hρ).2.2.1;rcases le_or_gt |ρ.im| U with hU' | hU'
   ·exact Or.inl ⟨hρ,hgt14,hU'⟩
   ·exact Or.inr ⟨hρ,hU',him⟩
  ·rintro (⟨hρ,_,_⟩ | ⟨hρ,_,_⟩)<;>exact hρ
 have hd23:Disjoint Z2 Z3:=by
  rw[Finset.disjoint_left];intro ρ h2 h3;simp only[Z2,Z3,Finset.mem_filter] at h2 h3;linarith
 have hZ2_sum:∑ ρ∈Z2,m ρ=Nle U:=by
  change _=∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U),m ρ
  congr 1;ext ρ;simp only[Z2,Finset.mem_filter];exact ⟨fun ⟨hρ,_,hU'⟩=>⟨hρ,hU'⟩,fun ⟨hρ,hU'⟩=>⟨hρ,h14_gt ρ hρ,hU'⟩⟩
 have hZ3_sum:∑ ρ∈Z3,m ρ=Nle T-Nle U:=by
  have hu:Z.filter (fun ρ=>|ρ.im|≤T)=Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3:=by
   ext ρ;simp only[Z3,Finset.mem_union,Finset.mem_filter];constructor
   ·rintro ⟨hρ,hT'⟩
    rcases le_or_gt |ρ.im| U with hU' | hU'
    ·exact Or.inl ⟨hρ,hU'⟩
    ·exact Or.inr ⟨hρ,hU',hT'⟩
   ·rintro (⟨hρ,hU'⟩ | ⟨hρ,_,hT'⟩)
    ·exact ⟨hρ,hU'.trans hUT⟩
    ·exact ⟨hρ,hT'⟩
  have hd_UT:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) Z3:=by
   rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Z3,Finset.mem_filter] at h1 h3;linarith
  have hnt:Nle T=Nle U+∑ ρ∈Z3,m ρ:=by
   change ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤T),m ρ=_;rw[hu,Finset.sum_union hd_UT]
  linarith
 have hZ2:∑ ρ∈Z2,w ρ≤Cm*(Nle U/U+∫ v in (14:ℝ)..U,zetaNUpper v/v^2):=by
  have hstep1:∑ ρ∈Z2,w ρ≤Cm*∑ ρ∈Z2,m ρ*(1/|ρ.im|):=by
   rw[Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact (hw2 ρ hρZ h1 hU').trans_eq (by ring)
  have hg_cont2:ContinuousOn (fun v:ℝ=>1/v^2) (Set.Icc 14 U):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z2,m ρ*(1/|ρ.im|) ≤ (∑ ρ∈Z2,m ρ)*(1/U)+∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2):=by
   refine stieltjes_sum_le Z2 m (fun ρ _=>hm_nn ρ) 14 U h14U (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v) (fun v=>1/v^2) hg_cont2 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,h1,hU'⟩:=Finset.mem_filter.mp hρ;exact inv_sub_inv_eq_integral (by linarith) hU' |> fun eq=>by linarith)
    zetaNUpper ((zetaNUpper_continuousOn (by norm_num:(0:ℝ)<14)).mono (fun v (hv:v∈Set.Icc 14 U)=>hv.1))
    (fun v hv=>by
     have hsub:Z2.filter (fun ρ=>|ρ.im|<v)⊆Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Z2,Finset.mem_filter] at hρ ⊢;exact ⟨hρ.1.1,hρ.2.le⟩
     exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)).trans (hNle_ub (by linarith[hv.1]) (hv.2.trans hUT)))
  rw[hZ2_sum,mul_one_div] at hst;have hint_eq:∫ v in (14:ℝ)..U,zetaNUpper v*(1/v^2)=∫ v in (14:ℝ)..U,zetaNUpper v/v^2 := intervalIntegral.integral_congr fun v _=>by ring
  rw[hint_eq] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left hst hCm)
 have hCt:0≤Ct:=hCm.trans hCmCt;have hZ3:∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4))):=by
  have hstep1:∑ ρ∈Z3,w ρ≤Ct*(U^2*∑ ρ∈Z3,m ρ*(1/|ρ.im|^3)):=by
   rw[Finset.mul_sum,Finset.mul_sum];refine Finset.sum_le_sum fun ρ hρ=>?_
   obtain ⟨hρZ,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact (hw3 ρ hρZ hU' hT').trans_eq (by ring)
  have hg_cont4:ContinuousOn (fun v:ℝ=>3/v^4) (Set.Icc U T):=fun v hv =>
   (continuousAt_const.div (continuousAt_id.pow 4) (pow_ne_zero 4 (by change v≠0;linarith[hv.1]))).continuousWithinAt
  have hst:∑ ρ∈Z3,m ρ*(1/|ρ.im|^3) ≤ (∑ ρ∈Z3,m ρ)*(1/T^3)+∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4):=by
   refine stieltjes_sum_le Z3 m (fun ρ _=>hm_nn ρ) U T hUT (fun ρ hρ=>(Finset.mem_filter.mp hρ).2) (fun v=>1/v^3) (fun v=>3/v^4) hg_cont4 (fun v _=>by positivity) (fun ρ hρ=>by
     obtain ⟨_,hU',hT'⟩:=Finset.mem_filter.mp hρ;exact inv_cube_sub_inv_cube_eq_integral (by linarith) hT' |> fun eq=>by linarith)
    (fun v=>zetaNUpper v-Nle U)
    (((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).sub continuousOn_const)
    (fun v hv=>by
     have hsub:Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v) ⊆ Z.filter (fun ρ=>|ρ.im|≤v):=by
      intro ρ hρ;simp only[Finset.mem_union,Finset.mem_filter,Z3] at hρ ⊢;rcases hρ with ⟨hρZ,hU'⟩ | ⟨⟨hρZ,_,_⟩,hlt⟩
      ·exact ⟨hρZ,hU'.trans hv.1⟩
      ·exact ⟨hρZ,hlt.le⟩
     have hd_sub:Disjoint (Z.filter (fun ρ=>|ρ.im|≤U)) (Z3.filter (fun ρ=>|ρ.im|<v)):=by
      rw[Finset.disjoint_left];intro ρ h1 h3;simp only[Finset.mem_filter,Z3] at h1 h3;linarith
     have hsum_le:Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ≤Nle v:=by
      calc Nle U+∑ ρ∈Z3.filter (fun ρ=>|ρ.im|<v),m ρ = ∑ ρ∈Z.filter (fun ρ=>|ρ.im|≤U) ∪ Z3.filter (fun ρ=>|ρ.im|<v),m ρ := (Finset.sum_union hd_sub).symm
       _≤Nle v:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>hm_nn _)
     linarith[hNle_ub (by linarith[hv.1]) hv.2])
  rw[hZ3_sum,mul_one_div] at hst;exact hstep1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hst (sq_nonneg U)) hCt)
 have hI3_int:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = (∫ v in U..T,zetaNUpper v*(3/v^4))-Nle U*(1/U^3-1/T^3):=by
  have hc1:ContinuousOn (fun v:ℝ=>zetaNUpper v*(3/v^4)) (Set.Icc U T) := ((zetaNUpper_continuousOn hUpos).mono (fun v (hv:v∈Set.Icc U T)=>hv.1)).mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hc2:ContinuousOn (fun v:ℝ=>Nle U*(3/v^4)) (Set.Icc U T) := continuousOn_const.mul (continuousOn_const.div (continuousOn_id.pow 4) (fun v hv=>pow_ne_zero 4 (by change v≠0;linarith[hv.1])))
  have hsub:∫ v in U..T,(zetaNUpper v-Nle U)*(3/v^4) = ∫ v in U..T,(zetaNUpper v*(3/v^4)-Nle U*(3/v^4)) := intervalIntegral.integral_congr fun v _=>by ring
  rw[hsub,intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hUT) (hc2.intervalIntegrable_of_Icc hUT), intervalIntegral.integral_const_mul,← inv_cube_sub_inv_cube_eq_integral hUpos hUT]
 have hNleU_nn:0≤Nle U:=Finset.sum_nonneg fun ρ _=>hm_nn ρ
 have hcancel:Cm*(Nle U/U)+Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3))) ≤ Ct*(U^2*zetaNUpper T/T^3):=by
  have h1:U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) = U^2*Nle T/T^3-Nle U/U:=by field_simp[hUpos.ne',hTpos.ne'];ring
  rw[h1];have hNT:U^2*Nle T/T^3≤U^2*zetaNUpper T/T^3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hNle_ub (by linarith) le_rfl) (sq_nonneg U)) (by positivity)
  have hdiff:(Cm-Ct)*(Nle U/U)≤0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg hNleU_nn hUpos.le)
  nlinarith
 have hI2:=integral_zetaNUpper_div_sq (by norm_num:(3:ℝ)≤14) h14U
 have hI3:=integral_zetaNUpper_div_quart hU20 hUT;rw[hI3_int] at hZ3;rw[hpart,Finset.sum_union hd23];have hZ2':∑ ρ∈Z2,w ρ≤Cm*(Nle U/U)+Cm*zetaTailPart2 14 U:=by
  have:=mul_le_mul_of_nonneg_left hI2 hCm;linarith
 have hZ3':∑ ρ∈Z3,w ρ ≤ Ct*(U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)))+Ct*zetaSumPart3 U:=by
  have h1:U^2*((Nle T-Nle U)/T^3+((∫ v in U..T,zetaNUpper v*(3/v^4)) - Nle U*(1/U^3-1/T^3))) = U^2*((Nle T-Nle U)/T^3-Nle U*(1/U^3-1/T^3)) + U^2*(∫ v in U..T,zetaNUpper v*(3/v^4)):=by ring
  rw[h1] at hZ3;have:=mul_le_mul_of_nonneg_left hI3 hCt;linarith
 linarith
lemma integral_finset_sum_gen {ι E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s:Finset ι) (f:ι→ℝ→E) {a b:ℝ} (hf:∀ i∈s,IntervalIntegrable (f i) volume a b) : ∫ t in a..b,(∑ i∈s,f i t)=∑ i∈s,∫ t in a..b,f i t:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert k s hks ih =>
  have hk:=hf k (Finset.mem_insert_self k s);have hs:∀ i∈s,IntervalIntegrable (f i) volume a b:=fun i hi=>hf i (Finset.mem_insert_of_mem hi)
  have hsum_int:IntervalIntegrable (fun t=>∑ i∈s,f i t) volume a b:=by
   clear hk ih hf hks;induction s using Finset.induction_on with
   | empty=>simp
   | @insert j t hjt iht =>
    have h1:=hs j (Finset.mem_insert_self j t);have h2:=iht (fun i hi=>hs i (Finset.mem_insert_of_mem hi))
    have heq:(fun x=>∑ i∈insert j t,f i x)=fun x=>f j x+∑ i∈t,f i x:=by
     ext x;rw[Finset.sum_insert hjt]
    rw[heq];exact h1.add h2
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq,intervalIntegral.integral_add hk hsum_int,ih hs,Finset.sum_insert hks]
lemma continuousOn_sum_gen {ι E:Type*} [NormedAddCommGroup E] (s:Finset ι) (f:ι→ℝ→E) (S:Set ℝ) (hf:∀ i∈s,ContinuousOn (f i) S) : ContinuousOn (fun t=>∑ i∈s,f i t) S:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using continuousOn_const (c:=(0:E))
 | @insert k s hks ih =>
  have heq:(fun t=>∑ i∈insert k s,f i t)=fun t=>f k t+∑ i∈s,f i t:=by
   ext t;rw[Finset.sum_insert hks]
  rw[heq];exact (hf k (Finset.mem_insert_self k s)).add (ih fun i hi=>hf i (Finset.mem_insert_of_mem hi))
def psi1 (t:ℝ):ℝ := ∑ n∈Finset.Icc 1 ⌊t⌋₊,(t-(n:ℝ))*ArithmeticFunction.vonMangoldt n
def gL (y δ t:ℝ):ℝ:=(1/δ)*(1+Real.log (t/y)/δ)/t
def gL' (y δ t:ℝ):ℝ:=(1/δ)*(1/δ-1-Real.log (t/y)/δ)/t^2
def gR (y δ t:ℝ):ℝ:=(1/δ)*(1-Real.log (t/y)/δ)/t
def gR' (y δ t:ℝ):ℝ:=(1/δ)*(-(1/δ)-1+Real.log (t/y)/δ)/t^2
lemma hasDerivAt_gL {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gL y δ) (gL' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1+Real.log (x/y)/δ)) (1/(δ^2*t)) t:=by
  have h1:=((hd_log.div_const δ).const_add (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gL';field_simp[hδ.ne',ht.ne'];ring
lemma hasDerivAt_gR {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht:0<t) : HasDerivAt (gR y δ) (gR' y δ t) t:=by
 have hd_log:HasDerivAt (fun x:ℝ=>Real.log (x/y)) (1/t) t:=by
  have h1:HasDerivAt (fun x:ℝ=>x/y) (1/y) t:=(hasDerivAt_id t).div_const y
  have h2:=h1.log (div_pos ht hy).ne';refine h2.congr_deriv ?_;field_simp[hy.ne',ht.ne']
 have hd_num:HasDerivAt (fun x:ℝ=>(1/δ)*(1-Real.log (x/y)/δ)) (-(1/(δ^2*t))) t:=by
  have h1:=((hd_log.div_const δ).const_sub (1:ℝ)).const_mul (1/δ);refine h1.congr_deriv ?_;field_simp[hδ.ne',ht.ne']
 have hq:=hd_num.div (hasDerivAt_id' t) ht.ne';refine hq.congr_deriv ?_;unfold gR';field_simp[hδ.ne',ht.ne'];ring
lemma gL_left {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ (y*rexp (-δ))=0:=by
 unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gL y δ y=1/(δ*y):=by
 unfold gL;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_mid {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ y=1/(δ*y):=by
 unfold gR;rw[div_self hy.ne',Real.log_one];field_simp[hy.ne',hδ.ne'];ring
lemma gR_right {y δ:ℝ} (hy:0<y) (hδ:0<δ):gR y δ (y*rexp δ)=0:=by
 unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp];field_simp[hδ.ne'];ring
lemma gL'_nonneg {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (hδ1:δ≤1/2) (ht0:0<t) (hty:t≤y):0≤gL' y δ t:=by
 unfold gL';have hlog:Real.log (t/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hty)
 have h1:1≤1/δ:=(le_div_iff₀ hδ).mpr (by linarith)
 have hnum:0≤1/δ-1-Real.log (t/y)/δ:=by
  have:Real.log (t/y)/δ≤0:=div_nonpos_of_nonpos_of_nonneg hlog hδ.le;linarith
 positivity
lemma gR'_nonpos {y δ t:ℝ} (hy:0<y) (hδ:0<δ) (ht0:0<t) (htb:t≤y*rexp δ):gR' y δ t≤0:=by
 unfold gR';have hlog:Real.log (t/y)≤δ:=by
  have:t/y≤rexp δ:=(div_le_iff₀ hy).mpr (by linarith)
  calc Real.log (t/y)≤Real.log (rexp δ):=Real.log_le_log (by positivity) this
   _=δ:=Real.log_exp δ
 have hnum:-(1/δ)-1+Real.log (t/y)/δ≤0:=by
  have:Real.log (t/y)/δ≤1:=(div_le_one hδ).mpr hlog;have:0<1/δ:=by positivity
  linarith
 exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnum) (sq_nonneg t)
lemma continuousOn_gL {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gL' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gL' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1/δ-1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma continuousOn_gR {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(1-Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.sub (hlog.div_const δ))
 exact (hnum.div (continuousAt_id (x:=t)) ht0.ne').continuousWithinAt
lemma continuousOn_gR' {y δ a b:ℝ} (hy:0<y) (ha:0<a) : ContinuousOn (gR' y δ) (Set.Icc a b):=fun t ht=>by
 have ht0:0<t:=lt_of_lt_of_le ha ht.1;have hty:t/y≠0:=(div_pos ht0 hy).ne';have hlog:ContinuousAt (fun x:ℝ=>Real.log (x/y)) t := (Real.continuousAt_log hty).comp (f:=fun x:ℝ=>x/y) ((continuousAt_id (x:=t)).div_const y)
 have hnum:ContinuousAt (fun x:ℝ=>1/δ*(-(1/δ)-1+Real.log (x/y)/δ)) t := continuousAt_const.mul (continuousAt_const.add (hlog.div_const δ))
 have hden:ContinuousAt (fun x:ℝ=>x^2) t:=(continuousAt_id (x:=t)).pow 2
 exact (hnum.div hden (pow_ne_zero 2 ht0.ne')).continuousWithinAt
lemma ibp_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {F F':ℝ→ℂ} (hderiv:∀ t∈Set.Icc (y*rexp (-δ)) (y*rexp δ),HasDerivAt F (F' t) t) (hF'_cont:ContinuousOn F' (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : -(∫ t in (y*rexp (-δ))..y,F t*(gL' y δ t:ℂ)) - (∫ t in y..(y*rexp δ),F t*(gR' y δ t:ℂ)) = (∫ t in (y*rexp (-δ))..y,F' t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),F' t*(gR y δ t:ℂ)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hF_cont:ContinuousOn F (Set.Icc a b):=fun t ht =>
  (hderiv t ht).continuousAt.continuousWithinAt
 have hF_contL:ContinuousOn F (Set.Icc a y):=hF_cont.mono (Set.Icc_subset_Icc_right hyb);have hF_contR:ContinuousOn F (Set.Icc y b):=hF_cont.mono (Set.Icc_subset_Icc_left hay);have hF'_contL:ContinuousOn F' (Set.Icc a y):=hF'_cont.mono (Set.Icc_subset_Icc_right hyb);have hF'_contR:ContinuousOn F' (Set.Icc y b):=hF'_cont.mono (Set.Icc_subset_Icc_left hay);have hgL_c:ContinuousOn (fun t:ℝ=>(gL y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0)
 have hgL'_c:ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy ha0)
 have hgR_c:ContinuousOn (fun t:ℝ=>(gR y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy)
 have hgR'_c:ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy hy)
 have iL1:IntervalIntegrable (fun t=>F' t*(gL y δ t:ℂ)) volume a y := (hF'_contL.mul hgL_c).intervalIntegrable_of_Icc hay
 have iL2:IntervalIntegrable (fun t=>F t*(gL' y δ t:ℂ)) volume a y := (hF_contL.mul hgL'_c).intervalIntegrable_of_Icc hay
 have iR1:IntervalIntegrable (fun t=>F' t*(gR y δ t:ℂ)) volume y b := (hF'_contR.mul hgR_c).intervalIntegrable_of_Icc hyb
 have iR2:IntervalIntegrable (fun t=>F t*(gR' y δ t:ℂ)) volume y b := (hF_contR.mul hgR'_c).intervalIntegrable_of_Icc hyb
 have hL:(∫ t in a..y,F' t*(gL y δ t:ℂ))+(∫ t in a..y,F t*(gL' y δ t:ℂ)) = F y*(gL y δ y:ℂ)-F a*(gL y δ a:ℂ):=by
  rw[← intervalIntegral.integral_add iL1 iL2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gL y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;exact (hderiv t ⟨ht.1,ht.2.trans hyb⟩).mul ((hasDerivAt_gL hy hδ (lt_of_lt_of_le ha0 ht.1)).ofReal_comp))
   (iL1.add iL2)
 have hR:(∫ t in y..b,F' t*(gR y δ t:ℂ))+(∫ t in y..b,F t*(gR' y δ t:ℂ)) = F b*(gR y δ b:ℂ)-F y*(gR y δ y:ℂ):=by
  rw[← intervalIntegral.integral_add iR1 iR2];exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>F t*(gR y δ t:ℂ)) (fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;exact (hderiv t ⟨hay.trans ht.1,ht.2⟩).mul ((hasDerivAt_gR hy hδ (lt_of_lt_of_le hy ht.1)).ofReal_comp))
   (iR1.add iR2)
 rw[gL_left hy hδ,gL_mid hy hδ] at hL;rw[gR_right hy hδ,gR_mid hy hδ] at hR;simp only[Complex.ofReal_zero,mul_zero,sub_zero,zero_sub] at hL hR;linear_combination -(hL+hR)
lemma change_var_tent {y δ:ℝ} (hy:0<y) (hδ:0<δ) {H:ℝ→ℂ} (hH_cont:ContinuousOn H (Set.Icc (y*rexp (-δ)) (y*rexp δ))) : (∫ t in (y*rexp (-δ))..y,H t*(gL y δ t:ℂ)) + (∫ t in y..(y*rexp δ),H t*(gR y δ t:ℂ)) = ∫ v in (-δ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hL:∫ t in a..y,H t*(gL y δ t:ℂ) = ∫ v in (-δ)..0,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=-δ) (b:=0) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gL y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gL y δ t:ℂ)) (Set.Icc a y) := (hH_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL hy ha0))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le (by linarith)] at hv
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le (by linarith)] at hv
  have hg:y*rexp v*gL y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gL;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos hv.2];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne'];ring
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hR:∫ t in y..b,H t*(gR y δ t:ℂ) = ∫ v in (0:ℝ)..δ,(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v):=by
  have hsub:=intervalIntegral.integral_deriv_smul_comp' (a:=0) (b:=δ) (f:=fun v:ℝ=>y*rexp v) (f':=fun v:ℝ=>y*rexp v) (g:=fun t:ℝ=>H t*(gR y δ t:ℂ)) (fun v _=>(Real.hasDerivAt_exp v).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    have hcont:ContinuousOn (fun t:ℝ=>H t*(gR y δ t:ℂ)) (Set.Icc y b) := (hH_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR hy hy))
    refine hcont.mono ?_;rintro _ ⟨v,hv,rfl⟩;rw[Set.uIcc_of_le hδ.le] at hv;exact ⟨by simpa using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩)
  rw[show y*rexp 0=y by simp] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun v hv=>?_
  rw[Set.uIcc_of_le hδ.le] at hv;have hg:y*rexp v*gR y δ (y*rexp v)=(1/δ)*(1-|v|/δ):=by
   unfold gR;rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg hv.1];have hpos:y*rexp v≠0:=by positivity
   field_simp[hpos,hδ.ne']
  simp only[Function.comp_apply,Complex.real_smul];rw[mul_left_comm,← Complex.ofReal_mul,hg,mul_comm]
 have hcont_v:ContinuousOn (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*H (y*rexp v)) (Set.Icc (-δ) δ):=by
  have hK:Continuous (fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)) := Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ)))
  refine hK.continuousOn.mul (hH_cont.comp (continuous_const.mul Real.continuous_exp).continuousOn ?_);intro v hv;exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hy.le, mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hy.le⟩
 rw[hL,hR,intervalIntegral.integral_add_adjacent_intervals ((hcont_v.mono (Set.Icc_subset_Icc_right hδ.le)).intervalIntegrable_of_Icc (by linarith)) ((hcont_v.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hδ.le)]
lemma ibp_max_sub_eq_smoothPhi {y δ:ℝ} (hy:0<y) (hδ:0<δ) {n:ℕ} (hn:1≤n) : -(∫ t in (y*rexp (-δ))..y,max (t-(n:ℝ)) 0*gL' y δ t) - (∫ t in y..(y*rexp δ),max (t-(n:ℝ)) 0*gR' y δ t) = smoothPhi δ (Real.log ((n:ℝ)/y)):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set nr:ℝ:=(n:ℝ);have ha0:0<a:=by positivity
 have hn0:0<nr:=by dsimp [nr];exact_mod_cast (by omega:0<n)
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);let K:ℝ→ℝ:=fun v=>(1/δ)*(1-|v|/δ)
 have hcvL:∀ u v:ℝ,a≤u→u≤v→v≤y → ∫ t in u..v,gL y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hau huv hvy;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlv:Real.log (v/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hvy)
  have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gL y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gL (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gL K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonpos (hw.2.trans hlv)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne'];ring
 have hcvR:∀ u v:ℝ,y≤u→u≤v→v≤b → ∫ t in u..v,gR y δ t=∫ w in Real.log (u/y)..Real.log (v/y),K w:=by
  intro u v hyu huv hvb;have hu0:0<u:=lt_of_lt_of_le hy hyu;have hv0:0<v:=lt_of_lt_of_le hu0 huv;have hlu:0≤Real.log (u/y):=Real.log_nonneg ((one_le_div hy).mpr hyu);have hluv:Real.log (u/y)≤Real.log (v/y) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right huv hy.le)
  have hsub:=intervalIntegral.integral_comp_mul_deriv' (a:=Real.log (u/y)) (b:=Real.log (v/y)) (f:=fun w:ℝ=>y*rexp w) (f':=fun w:ℝ=>y*rexp w) (g:=gR y δ) (fun w _=>(Real.hasDerivAt_exp w).const_mul y) ((continuous_const.mul Real.continuous_exp).continuousOn) (by
    refine (continuousOn_gR (b:=v) hy hu0).mono ?_;rintro _ ⟨w,hw,rfl⟩;rw[Set.uIcc_of_le hluv] at hw;exact ⟨by calc u=y*rexp (Real.log (u/y)):=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']
         _≤y*rexp w:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.1) hy.le, by calc y*rexp w≤y*rexp (Real.log (v/y)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw.2) hy.le
         _=v:=by rw[Real.exp_log (by positivity)];field_simp[hy.ne']⟩)
  rw[Real.exp_log (by positivity),Real.exp_log (by positivity), mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne'] at hsub
  rw[← hsub];refine intervalIntegral.integral_congr fun w hw=>?_
  rw[Set.uIcc_of_le hluv] at hw;unfold gR K;simp only[Function.comp_apply];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp,abs_of_nonneg (hlu.trans hw.1)];have hpos:y*rexp w≠0:=by positivity
  field_simp[hpos,hδ.ne']
 have hK_tail:∀ w:ℝ,-δ≤w→w≤δ→∫ v in w..δ,K v=smoothPhi δ w:=by
  intro w hw1 hw2;rw[← tent_integral_eq_smoothPhi hδ (w:=w)];have hi1:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw1 w;have hi2:=intervalIntegrable_tent_step (a:=(1:ℝ)) hδ hw2 w;rw[← intervalIntegral.integral_add_adjacent_intervals hi1 hi2];have h0:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=0:=by
   have:∫ v in (-δ)..w,K v*(if w≤v then (1:ℝ) else 0)=∫ v in (-δ)..w,(0:ℝ):=by
    refine intervalIntegral.integral_congr_ae ?_;filter_upwards [ae_iff.mpr (by simp:volume {v:ℝ | ¬ v≠w}=0)] with v hne hmem
    rw[Set.uIoc_of_le hw1] at hmem;rw[ite_eq_right (not_le_of_gt (lt_of_le_of_ne hmem.2 hne)),mul_zero]
   rw[this,intervalIntegral.integral_zero]
  have hpos:∫ v in w..δ,K v*(if w≤v then (1:ℝ) else 0)=∫ v in w..δ,K v:=by
   refine intervalIntegral.integral_congr fun v hv=>?_
   rw[Set.uIcc_of_le hw2] at hv;rw[ite_eq_left hv.1,mul_one]
  dsimp [K] at h0 hpos ⊢;rw[h0,zero_add,hpos]
 have hftcL:∀ u v:ℝ,a≤u→u≤v→v≤y → -(∫ t in u..v,(t-nr)*gL' y δ t)=(u-nr)*gL y δ u-(v-nr)*gL y δ v+∫ t in u..v,gL y δ t:=by
  intro u v hau huv _;have hu0:0<u:=lt_of_lt_of_le ha0 hau;have i1:IntervalIntegrable (fun t=>gL y δ t) volume u v := (continuousOn_gL hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gL' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gL' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gL y δ t) (f':=fun t=>gL y δ t+(t-nr)*gL' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gL hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hftcR:∀ u v:ℝ,y≤u→u≤v→v≤b → -(∫ t in u..v,(t-nr)*gR' y δ t)=(u-nr)*gR y δ u-(v-nr)*gR y δ v+∫ t in u..v,gR y δ t:=by
  intro u v hyu huv _;have hu0:0<u:=lt_of_lt_of_le hy hyu;have i1:IntervalIntegrable (fun t=>gR y δ t) volume u v := (continuousOn_gR hy hu0).intervalIntegrable_of_Icc huv
  have i2:IntervalIntegrable (fun t=>(t-nr)*gR' y δ t) volume u v := ((continuousOn_id.sub continuousOn_const).mul (continuousOn_gR' hy hu0)).intervalIntegrable_of_Icc huv
  have h1:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t=>(t-nr)*gR y δ t) (f':=fun t=>gR y δ t+(t-nr)*gR' y δ t) (a:=u) (b:=v) (fun t ht=>by
    rw[Set.uIcc_of_le huv] at ht;have h:=((hasDerivAt_id' t).sub_const nr).mul (hasDerivAt_gR hy hδ (lt_of_lt_of_le hu0 ht.1));exact h.congr_deriv (by ring))
   (i1.add i2)
  rw[intervalIntegral.integral_add i1 i2] at h1;linarith
 have hmax_cont:Continuous (fun t:ℝ=>max (t-nr) 0) := (continuous_id.sub continuous_const).max continuous_const
 by_cases hna:nr≤a
 ·have hL:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hay] at ht;rw[max_eq_left (by linarith[ht.1])]
  have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
    rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
  rw[hL,hR];have e1:=hftcL a y le_rfl hay le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[gL_left hy hδ,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL a y le_rfl hay le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (a/y)=-δ by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp], show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1
  rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one], show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
  have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hsumK:(∫ w in (-δ)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=1:=by
   rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ
  have hlog_le:Real.log (nr/y)≤-δ:=by
   calc Real.log (nr/y)≤Real.log (a/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna hy.le)
    _=-δ:=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
  rw[smoothPhi_eq_one_of_le hlog_le];linarith
 ·push Not at hna
  by_cases hny:nr≤y
  ·have hcontL:ContinuousOn (fun t=>max (t-nr) 0*gL' y δ t) (Set.Icc a y) := hmax_cont.continuousOn.mul (continuousOn_gL' hy ha0)
   have hsplitL:∫ t in a..y,max (t-nr) 0*gL' y δ t = (∫ t in a..nr,max (t-nr) 0*gL' y δ t)+∫ t in nr..y,max (t-nr) 0*gL' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontL.mono (Set.Icc_subset_Icc_right hny)).intervalIntegrable_of_Icc hna.le) ((hcontL.mono (Set.Icc_subset_Icc_left hna.le)).intervalIntegrable_of_Icc hny)).symm;have hL0:∫ t in a..nr,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..nr,max (t-nr) 0*gL' y δ t=∫ t in a..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hna.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   have hL1:∫ t in nr..y,max (t-nr) 0*gL' y δ t=∫ t in nr..y,(t-nr)*gL' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hny] at ht;rw[max_eq_left (by linarith[ht.1])]
   have hR:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
     rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_left (by linarith[ht.1])]
   rw[hsplitL,hL0,zero_add,hL1,hR];have e1:=hftcL nr y hna.le hny le_rfl;have e2:=hftcR y b le_rfl hyb le_rfl;rw[sub_self,zero_mul,zero_sub,gL_mid hy hδ] at e1;rw[gR_right hy hδ,gR_mid hy hδ] at e2;have hI1:=hcvL nr y hna.le hny le_rfl;have hI2:=hcvR y b le_rfl hyb le_rfl;rw[show Real.log (y/y)=0 by rw[div_self hy.ne',Real.log_one]] at hI1 hI2
   rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
   have hKc:Continuous K:=continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ));have hlog1:-δ≤Real.log (nr/y):=by
    calc -δ=Real.log (a/y):=by dsimp [a];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
     _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hna.le hy.le)
   have hlog2:Real.log (nr/y)≤δ:=by
    have:Real.log (nr/y)≤0:=Real.log_nonpos (by positivity) ((div_le_one hy).mpr hny)
    linarith
   have hsumK:(∫ w in Real.log (nr/y)..0,K w)+(∫ w in (0:ℝ)..δ,K w)=smoothPhi δ (Real.log (nr/y)):=by
    rw[intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable _ _) (hKc.intervalIntegrable _ _)];exact hK_tail _ hlog1 hlog2
   linarith
  ·push Not at hny
   have hL0:∫ t in a..y,max (t-nr) 0*gL' y δ t=0:=by
    have:∫ t in a..y,max (t-nr) 0*gL' y δ t=∫ t in a..y,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hay] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
    rw[this,intervalIntegral.integral_zero]
   by_cases hnb:nr≤b
   ·have hcontR:ContinuousOn (fun t=>max (t-nr) 0*gR' y δ t) (Set.Icc y b) := hmax_cont.continuousOn.mul (continuousOn_gR' hy hy)
    have hsplitR:∫ t in y..b,max (t-nr) 0*gR' y δ t = (∫ t in y..nr,max (t-nr) 0*gR' y δ t)+∫ t in nr..b,max (t-nr) 0*gR' y δ t := (intervalIntegral.integral_add_adjacent_intervals ((hcontR.mono (Set.Icc_subset_Icc_right hnb)).intervalIntegrable_of_Icc hny.le) ((hcontR.mono (Set.Icc_subset_Icc_left hny.le)).intervalIntegrable_of_Icc hnb)).symm;have hR0:∫ t in y..nr,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..nr,max (t-nr) 0*gR' y δ t=∫ t in y..nr,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hny.le] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hR1:∫ t in nr..b,max (t-nr) 0*gR' y δ t=∫ t in nr..b,(t-nr)*gR' y δ t := intervalIntegral.integral_congr fun t ht=>by
      rw[Set.uIcc_of_le hnb] at ht;rw[max_eq_left (by linarith[ht.1])]
    rw[hL0,hsplitR,hR0,zero_add,hR1];have e2:=hftcR nr b hny.le hnb le_rfl;rw[sub_self,zero_mul,gR_right hy hδ] at e2;have hI2:=hcvR nr b hny.le hnb le_rfl;rw[show Real.log (b/y)=δ by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]] at hI2
    have hlog1:-δ≤Real.log (nr/y):=by
     have:0≤Real.log (nr/y):=Real.log_nonneg ((one_le_div hy).mpr hny.le);linarith
    have hlog2:Real.log (nr/y)≤δ:=by
     calc Real.log (nr/y)≤Real.log (b/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb hy.le)
      _=δ:=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
    rw[hK_tail _ hlog1 hlog2] at hI2;linarith
   ·push Not at hnb
    have hR0:∫ t in y..b,max (t-nr) 0*gR' y δ t=0:=by
     have:∫ t in y..b,max (t-nr) 0*gR' y δ t=∫ t in y..b,(0:ℝ) := intervalIntegral.integral_congr fun t ht=>by
       rw[Set.uIcc_of_le hyb] at ht;rw[max_eq_right (by linarith[ht.2]),zero_mul]
     rw[this,intervalIntegral.integral_zero]
    have hlog_ge:δ≤Real.log (nr/y):=by
     calc δ=Real.log (b/y):=by dsimp [b];rw[mul_div_cancel_left₀ _ hy.ne',Real.log_exp]
      _≤Real.log (nr/y):=Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hnb.le hy.le)
    rw[hL0,hR0,smoothPhi_eq_zero_of_ge hδ hlog_ge];ring
lemma smoothPsi_eq_ibp_psi1 {y δ:ℝ} (hy:0<y) (hδ:0<δ) : (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y))) = -(∫ t in (y*rexp (-δ))..y,psi1 t*gL' y δ t) - (∫ t in y..(y*rexp δ),psi1 t*gR' y δ t):=by
 set a:=y*rexp (-δ);set b:=y*rexp δ;set N:=⌊rexp δ*y⌋₊;have ha0:0<a:=by positivity
 have hay:a≤y:=mul_le_of_le_one_right hy.le (Real.exp_le_one_iff.mpr (by linarith))
 have hyb:y≤b:=le_mul_of_one_le_right hy.le (Real.one_le_exp hδ.le);have hpsi1_eq:∀ t∈Set.Icc a b, psi1 t=∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n:=by
  intro t ht;have ht0:0≤t:=le_trans ha0.le ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith[ht.2,show rexp δ*y=b by dsimp [b];ring])
  unfold psi1;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
  ·refine Finset.sum_congr rfl fun n hn=>by
    rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
  ·intro n hn hnot
   have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
   rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
 have hL:∫ t in a..y,psi1 t*gL' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in a..y,max (t-(n:ℝ)) 0*gL' y δ t:=by
  have heq:∫ t in a..y,psi1 t*gL' y δ t = ∫ t in a..y,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gL' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hay] at ht;rw[hpsi1_eq t ⟨ht.1,ht.2.trans hyb⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gL' hy ha0))).intervalIntegrable_of_Icc hay
 have hR:∫ t in y..b,psi1 t*gR' y δ t = ∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n * ∫ t in y..b,max (t-(n:ℝ)) 0*gR' y δ t:=by
  have heq:∫ t in y..b,psi1 t*gR' y δ t = ∫ t in y..b,∑ n∈Finset.Icc 1 N,ArithmeticFunction.vonMangoldt n*(max (t-(n:ℝ)) 0*gR' y δ t):=by
   refine intervalIntegral.integral_congr fun t ht=>?_
   rw[Set.uIcc_of_le hyb] at ht;rw[hpsi1_eq t ⟨hay.trans ht.1,ht.2⟩,Finset.sum_mul];refine Finset.sum_congr rfl fun n _=>by ring
  rw[heq,integral_finset_sum_gen]
  ·refine Finset.sum_congr rfl fun n _=>intervalIntegral.integral_const_mul _ _
  ·intro n _
   have hm:Continuous (fun t:ℝ=>max (t-(n:ℝ)) 0) := (continuous_id.sub continuous_const).max continuous_const
   exact (continuousOn_const.mul (hm.continuousOn.mul (continuousOn_gR' hy hy))).intervalIntegrable_of_Icc hyb
 rw[hL,hR,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun n hn=>?_
 rw[← ibp_max_sub_eq_smoothPhi hy hδ (Finset.mem_Icc.mp hn).1];ring
lemma ibp_tail_le_one {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : 4*rexp (2*δ)*(2*Real.log y+5)/(δ*y)≤1:=by
 have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hexp_pos:rexp δ≤1.01:=by
  have h1:=Real.add_one_le_exp (-δ);have h2:rexp δ*rexp (-δ)=1:=by rw[← Real.exp_add,add_neg_cancel,Real.exp_zero]
  nlinarith only[h1,h2,hδ_small,Real.exp_pos δ]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have hlog_ub:Real.log y≤4*y^(1/4:ℝ):=by
  have h1:(1/4:ℝ)*Real.log y≤rexp ((1/4:ℝ)*Real.log y) := (Real.add_one_le_exp _).trans' (by linarith)
  rw[mul_comm,← Real.rpow_def_of_pos hy_pos] at h1;linarith only[h1]
 have hy4_le:y^(1/4:ℝ)≤(√x)^(1/2:ℝ)*1.1:=by
  have hy_le:y≤1.01*x:=by nlinarith only[hy_hi,hexp_pos,hx0]
  have h1:y^(1/4:ℝ)≤(1.01*x)^(1/4:ℝ) := Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
  have h2:(1.01*x)^(1/4:ℝ)=(1.01:ℝ)^(1/4:ℝ)*(√x)^(1/2:ℝ):=by
   rw[Real.mul_rpow (by norm_num) hx0.le,Real.sqrt_eq_rpow,← Real.rpow_mul hx0.le];norm_num
  have h3:(1.01:ℝ)^(1/4:ℝ)≤1.1:=by
   have hpow:((1.01:ℝ)^(1/4:ℝ))^4≤(1.1:ℝ)^4:=by
    rw[← Real.rpow_natCast,← Real.rpow_mul (by norm_num)];norm_num
   have hnn:0≤(1.01:ℝ)^(1/4:ℝ):=Real.rpow_nonneg (by norm_num) _
   by_contra hgt;push Not at hgt;have:(1.1:ℝ)^4<((1.01:ℝ)^(1/4:ℝ))^4:=pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
   linarith only[hpow,this]
  have hnn:=Real.rpow_nonneg hsx_pos.le (1/2:ℝ);nlinarith only[h1,h2,h3,hnn]
 have hδy_ge:1.98*√x≤δ*y:=by
  have h1:2/√x*(0.99*x)≤δ*y := mul_le_mul hδ_lo (by nlinarith only[hy_lo,hexp_neg,hx0]) (by positivity) hδ0.le
  have h2:2/√x*(0.99*x)=1.98*√x:=by
   have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  linarith only[h1,h2]
 have hexp2:rexp (2*δ)≤1.05:=by
  rw[show 2*δ=δ+δ by ring,Real.exp_add];nlinarith only[hexp_pos,Real.exp_pos δ]
 have hsq_sx:(316:ℝ)≤(√x)^(1/2:ℝ):=by
  rw[← Real.sqrt_eq_rpow];exact Real.le_sqrt_of_sq_le (by linarith only[hsx_ge])
 have hsq_eq:(√x)^(1/2:ℝ)*(√x)^(1/2:ℝ)=√x:=by
  rw[← Real.rpow_add hsx_pos];norm_num
 have hlog_nn:0≤2*Real.log y+5:=by linarith only[Real.log_nonneg (by linarith only[hy_ge]:1≤y)]
 have hlog_y:2*Real.log y+5≤8.8*(√x)^(1/2:ℝ)+5:=by linarith only[hlog_ub,hy4_le]
 have hprod:4*rexp (2*δ)*(2*Real.log y+5)≤4.2*(8.8*(√x)^(1/2:ℝ)+5):=by
  nlinarith only[hexp2,hlog_y,hlog_nn,Real.exp_pos (2*δ)]
 have hnum_le:4*rexp (2*δ)*(2*Real.log y+5)≤δ*y:=by
  nlinarith only[hprod,hδy_ge,hsq_sx,hsq_eq]
 exact (div_le_one (by positivity)).mpr hnum_le
set_option maxHeartbeats 600000 in
theorem smooth_principal_sharp_bounds (hGRH:GRHHyp) {d:ℕ} [NeZero d] (hd:3≤d) {x y δ:ℝ} (hx:10000000000≤x) (hδ_lo:2/√x≤δ) (hδ_hi:δ≤32/√x) (hy_lo:x*rexp (-δ)≤y) (hy_hi:y≤x*rexp δ) : let S_princ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
  let U:=2/δ;let E_zeta:=√y * ((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1;let L_euler:=(d.primeFactors.card:ℝ)*Real.log (rexp δ*y);y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-E_zeta-L_euler≤S_princ ∧ S_princ≤y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2+E_zeta:=by
 classical
 intro S_princ U E_zeta L_euler;have hRH:=grh_implies_rh hGRH;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(100000:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hδ0:0<δ:=lt_of_lt_of_le (by positivity) hδ_lo
 have hδ_small:δ≤1/1000:=by
  have:32/√x≤32/100000:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hδ12:δ≤1/2:=by linarith only[hδ_small]
 have hU20:20≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hU_le_sx:U≤√x:=by
  dsimp [U];rw[div_le_iff₀ hδ0];have:=(div_le_iff₀ hsx_pos).mp hδ_lo;linarith only[this]
 set a:=y*rexp (-δ);set b:=y*rexp δ;have hexp_neg:0.99≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ),hδ_small]
 have hy_ge:9000000000≤y:=by nlinarith only[hx,hy_lo,hexp_neg]
 have hy_pos:0<y:=by linarith only[hy_ge]
 have ha_ge2:2≤a:=by dsimp [a];nlinarith only[hy_ge,hexp_neg]
 have ha0:0<a:=by linarith only[ha_ge2]
 have hay:a≤y:=mul_le_of_le_one_right hy_pos.le (Real.exp_le_one_iff.mpr (by linarith only[hδ0]))
 have hyb:y≤b:=le_mul_of_one_le_right hy_pos.le (Real.one_le_exp hδ0.le);let N:=⌊rexp δ*y⌋₊;let S_zeta:=∑ n∈Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y));have hN1:1≤N:=Nat.le_floor (by push_cast;nlinarith only[hy_ge,Real.one_le_exp hδ0.le])
 have hS_princ_eq:S_princ=∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)):=by
  dsimp [S_princ,N];rw[Complex.re_sum];refine Finset.sum_congr rfl fun n _=>?_
  by_cases hc:Nat.Coprime n d
  ·rw[ite_eq_left hc,MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hc),mul_one,Complex.ofReal_re]
  ·have hz:(1:DirichletCharacter ℂ d) (n:ZMod d)=0:=by
    simpa using ((1:DirichletCharacter ℂ d).apply_eq_zero_iff (n:ℤ)).2 (fun h=>hc (Nat.isCoprime_iff_coprime.mp h))
   rw[ite_eq_right hc,hz,mul_zero,Complex.zero_re,zero_mul]
 have hS_le:S_princ≤S_zeta:=by
  rw[hS_princ_eq];refine Finset.sum_le_sum fun n _=>?_
  have hphi_nn:0 ≤ smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   rw[← tent_integral_eq_smoothPhi hδ0];refine intervalIntegral.integral_nonneg (by linarith only[hδ0]) fun v hv=>?_
   have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
    have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
   split_ifs<;>positivity
  split_ifs
  ·exact le_rfl
  ·rw[zero_mul];exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hphi_nn
 have hS_diff:S_zeta-S_princ≤L_euler:=by
  rw[hS_princ_eq];have hsub_eq:S_zeta-∑ n∈Finset.Icc 1 N, (if Nat.Coprime n d then ArithmeticFunction.vonMangoldt n else (0:ℝ)) * smoothPhi δ (Real.log ((n:ℝ)/y)) = ∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):=by
   dsimp [S_zeta];rw[← Finset.sum_sub_distrib,Finset.sum_filter];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>ring
  rw[hsub_eq];have hphi_le1:∀ n:ℕ,smoothPhi δ (Real.log ((n:ℝ)/y))≤1:=fun n=>by
   calc smoothPhi δ (Real.log ((n:ℝ)/y)) = ∫ v in (-δ)..δ,((1/δ)*(1-|v|/δ))*(if Real.log ((n:ℝ)/y)≤v then (1:ℝ) else 0) := (tent_integral_eq_smoothPhi hδ0).symm
    _≤∫ v in (-δ)..δ,(1/δ)*(1-|v|/δ):=by
      refine intervalIntegral.integral_mono_on (by linarith only[hδ0]) (intervalIntegrable_tent_step (a:=(1:ℝ)) hδ0 (by linarith only[hδ0]) _) ((continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))).intervalIntegrable _ _) fun v hv=>?_
      have hK_nn:0≤(1/δ)*(1-|v|/δ):=by
       have:|v|/δ≤1:=(div_le_one hδ0).mpr (abs_le.mpr hv);exact mul_nonneg (by positivity) (by linarith only[this])
      split_ifs<;>linarith only[hK_nn]
    _=1:=Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ0
  have hle1:∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) ≤ ∑ n∈(Finset.range (N+1)).filter (fun n=>¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n:=by
   calc _≤∑ n∈(Finset.Icc 1 N).filter (fun n=>¬ Nat.Coprime n d),ArithmeticFunction.vonMangoldt n := Finset.sum_le_sum fun n _=>mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hphi_le1 n)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (fun n hn=>by
      simp only[Finset.mem_filter,Finset.mem_Icc,Finset.mem_range] at hn ⊢;exact ⟨by omega,hn.2⟩)
      (fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg)
  refine hle1.trans ((Conjectures.Goldbach.FiniteFixedNonunitMangoldt d N (by omega) hN1).trans ?_)
  have hNpos:(0:ℝ)<(N:ℝ):=by exact_mod_cast hN1
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hNpos (Nat.floor_le (by positivity))) (Nat.cast_nonneg _)
 let T:ℝ:=y^2;have hT3:3≤T:=by dsimp [T];nlinarith only[hy_ge]
 have hUT:U≤T:=by
  have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;have hsx_le_y:√x≤y:=by nlinarith only[hsq,hsx_ge,hy_lo,hexp_neg]
  have hy_le_T:y≤T:=by dsimp [T];nlinarith only[hy_ge]
  exact hU_le_sx.trans (hsx_le_y.trans hy_le_T)
 obtain ⟨Z,hZ_mem,_⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi 2 T le_rfl hT3;let M_term:ℝ→ℂ:=fun t=>((t^2/2:ℝ):ℂ)
 let Z_term:ℝ→ℂ:=fun t =>
  ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))
 let E1:ℝ→ℂ:=fun t=>(psi1 t:ℂ)-(M_term t-Z_term t)
 have hE1_bnd:∀ t∈Set.Icc a b,‖E1 t‖≤2*b^2*(Real.log T+5)/T+4*b:=by
  intro t ht;obtain ⟨Zt,hZt_mem,hZt_bnd⟩:=Conjectures.Goldbach.ZetaTruncatedExplicitPsi t T (ha_ge2.trans ht.1) hT3;have hZ_eq:Zt=Z:=by ext s;rw[hZt_mem,hZ_mem]
  rw[hZ_eq] at hZt_bnd;have ht0:0≤t:=ha0.le.trans ht.1;have hlog_nn:0≤Real.log T+5:=by linarith only[Real.log_nonneg (by linarith only[hT3]:1≤T)]
  have hsq:t^2≤b^2:=pow_le_pow_left₀ ht0 ht.2 2;refine hZt_bnd.trans ?_;gcongr;exact ht.2
 have hpsi1_cont:ContinuousOn (fun t:ℝ=>(psi1 t:ℂ)) (Set.Icc a b):=by
  refine Complex.continuous_ofReal.comp_continuousOn ?_;have heq:Set.EqOn psi1 (fun t=>∑ n∈Finset.Icc 1 N,max (t-(n:ℝ)) 0*ArithmeticFunction.vonMangoldt n) (Set.Icc a b):=fun t ht=>by
   have ht0:0≤t:=ha0.le.trans ht.1;have hfl_le:⌊t⌋₊≤N:=Nat.floor_mono (by linarith only[ht.2,show rexp δ*y=b by dsimp [b];ring])
   unfold psi1;dsimp only;symm;rw[← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
   ·refine Finset.sum_congr rfl fun n hn=>by
     rw[max_eq_left (by linarith[(Nat.le_floor_iff ht0).mp (Finset.mem_Icc.mp hn).2])]
   ·intro n hn hnot
    have hgt:⌊t⌋₊<n:=by simp only[Finset.mem_Icc] at hn hnot;omega
    rw[max_eq_right (by linarith[(Nat.floor_lt ht0).mp hgt]),zero_mul]
  exact (continuousOn_sum_gen _ _ _ fun n _ =>
   (((continuous_id.sub continuous_const).max continuous_const).continuousOn).mul continuousOn_const).congr heq
 have hM_cont:ContinuousOn M_term (Set.Icc a b) := Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id.pow 2).div_const 2);have hZ_cont:ContinuousOn Z_term (Set.Icc a b) := continuousOn_sum_gen _ _ _ fun ρ _=>fun t ht =>
   ((continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
 have hE1_cont:ContinuousOn E1 (Set.Icc a b):=hpsi1_cont.sub (hM_cont.sub hZ_cont);have hM_ibp:-(∫ t in a..y,M_term t*(gL' y δ t:ℂ))-(∫ t in y..b,M_term t*(gR' y δ t:ℂ)) = ((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ):=by
  have h1:=ibp_tent hy_pos hδ0 (F:=M_term) (F':=fun t:ℝ=>(t:ℂ)) (fun t _=>by
    have hd:HasDerivAt (fun u:ℝ=>u^2/2) t t:=by
     simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    exact hd.ofReal_comp)
   (Complex.continuous_ofReal.continuousOn)
  rw[h1,change_var_tent hy_pos hδ0 Complex.continuous_ofReal.continuousOn];have hm1:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ (1:ℂ) hδ0 one_ne_zero).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ)*((y*rexp v:ℝ):ℂ)) = fun v:ℝ=>(y:ℂ)*((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp ((1:ℂ)*(v:ℂ))):=by
   ext v;simp only[one_mul,Complex.ofReal_mul,Complex.ofReal_exp];ring
  rw[hfun,intervalIntegral.integral_const_mul,hm1];have hexp1:Complex.exp (((δ/2:ℝ):ℂ)*1)=(rexp (δ/2):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  have hexp2:Complex.exp (((-(δ/2):ℝ):ℂ)*1)=(rexp (-(δ/2)):ℂ):=by
   rw[mul_one,Complex.ofReal_exp]
  rw[hexp1,hexp2];push_cast;ring
 have hZ_ibp:-(∫ t in a..y,Z_term t*(gL' y δ t:ℂ))-(∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) = ∑ ρ∈Z,((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ) * (y:ℂ)^ρ*mellinKernel δ ρ/ρ:=by
  have hL_sum:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∑ ρ∈Z,∫ t in a..y,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=by
   have:∫ t in a..y,Z_term t*(gL' y δ t:ℂ) = ∫ t in a..y,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gL' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc a y) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).intervalIntegrable_of_Icc hay
  have hR_sum:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∑ ρ∈Z,∫ t in y..b,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=by
   have:∫ t in y..b,Z_term t*(gR' y δ t:ℂ) = ∫ t in y..b,∑ ρ∈Z,(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) * (gR' y δ t:ℂ):=intervalIntegral.integral_congr fun t _=>by dsimp [Z_term];rw[Finset.sum_mul]
   rw[this,integral_finset_sum_gen];intro ρ _;have hc:ContinuousOn (fun t:ℝ =>
     ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (Set.Icc y b) := fun t ht=>((continuousAt_const.mul
     (Complex.continuousAt_ofReal_cpow_const t (ρ+1) (Or.inr (lt_of_lt_of_le hy_pos ht.1).ne'))).div_const _).continuousWithinAt
   exact (hc.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).intervalIntegrable_of_Icc hyb
  rw[hL_sum,hR_sum,← Finset.sum_neg_distrib,← Finset.sum_sub_distrib];refine Finset.sum_congr rfl fun ρ hρ=>?_
  have hmem:=(hZ_mem ρ).mp hρ;have hρne:ρ≠0:=fun h=>by rw[h] at hmem;norm_num at hmem
  have hρ1ne:ρ+1≠0:=fun h=>by
   have:=congr_arg Complex.re h;simp only[Complex.add_re,Complex.one_re,Complex.zero_re] at this;linarith only[this,hmem.1]
  have hF'_cont:ContinuousOn (fun t:ℝ =>
    ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (Set.Icc a b) := fun t ht=>((continuousAt_const.mul
    (Complex.continuousAt_ofReal_cpow_const t ρ (Or.inr (lt_of_lt_of_le ha0 ht.1).ne'))).div_const ρ).continuousWithinAt
  have h1:=ibp_tent hy_pos hδ0 (F:=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^(ρ+1)/(ρ*(ρ+1))) (F':=fun t:ℝ=>((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(t:ℂ)^ρ/ρ) (fun t ht=>by
    have ht0:0<t:=lt_of_lt_of_le ha0 ht.1;have hcp:HasDerivAt (fun u:ℝ=>(u:ℂ)^(ρ+1)) ((ρ+1)*(t:ℂ)^ρ) t:=by
     have hslit:(t:ℂ)∈Complex.slitPlane:=Complex.ofReal_mem_slitPlane.mpr ht0;have h1:HasDerivAt (fun z:ℂ=>z^(ρ+1)) ((ρ+1)*(t:ℂ)^(ρ+1-1)) (t:ℂ):=by
      simpa[mul_one] using (hasDerivAt_id (t:ℂ)).cpow_const hslit (c:=ρ+1)
     simpa[add_sub_cancel_right] using h1.comp_ofReal
    have hd:=(hcp.const_mul ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)).div_const (ρ*(ρ+1));refine hd.congr_deriv ?_;field_simp[hρne,hρ1ne])
   hF'_cont
  rw[h1,change_var_tent hy_pos hδ0 hF'_cont];have hmρ:=(Conjectures.Goldbach.GmSmoothingKernelMellin δ ρ hδ0 hρne).1;have hfun:(fun v:ℝ=>(((1/δ)*(1-|v|/δ):ℝ):ℂ) * (((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*((y*rexp v:ℝ):ℂ)^ρ/ρ)) = fun v:ℝ=>(((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ/ρ) * ((((1/δ)*(1-|v|/δ):ℝ):ℂ)*Complex.exp (ρ*(v:ℂ))):=by
   ext v;have hpow:((y*rexp v:ℝ):ℂ)^ρ=(y:ℂ)^ρ*Complex.exp (ρ*(v:ℂ)):=by
    rw[Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg hy_pos.le (Real.exp_pos v).le, Complex.ofReal_exp,Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)];have hlog:Complex.log (Complex.exp (v:ℂ))=(v:ℂ):=by
     rw[← Complex.ofReal_exp,← Complex.ofReal_log (Real.exp_pos v).le,Real.log_exp]
    rw[hlog,show (v:ℂ)*ρ=ρ*(v:ℂ) by ring]
   rw[hpow];ring
  rw[hfun,intervalIntegral.integral_const_mul,hmρ];unfold mellinKernel;push_cast;ring
 have hE1_ibp:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ 8*rexp δ/δ+1:=by
  set Emax:=2*b^2*(Real.log T+5)/T+4*b;have hL_norm:‖∫ t in a..y,E1 t*(gL' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gL' y δ t:ℂ)‖) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0))).norm.intervalIntegrable_of_Icc hay
   have hi2:IntervalIntegrable (fun t=>Emax*gL' y δ t) volume a y := (continuousOn_const.mul (continuousOn_gL' hy_pos ha0)).intervalIntegrable_of_Icc hay
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hay (f:=fun t=>E1 t*(gL' y δ t:ℂ))
   have h2:∫ t in a..y,‖E1 t*(gL' y δ t:ℂ)‖≤∫ t in a..y,Emax*gL' y δ t:=by
    refine intervalIntegral.integral_mono_on hay hi1 hi2 fun t ht=>?_
    have hgnn:=gL'_nonneg hy_pos hδ0 hδ12 (lt_of_lt_of_le ha0 ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg hgnn];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨ht.1,ht.2.trans hyb⟩) hgnn
   have h3:∫ t in a..y,gL' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gL y δ) (fun t ht=>by rw[Set.uIcc_of_le hay] at ht;exact hasDerivAt_gL hy_pos hδ0 (lt_of_lt_of_le ha0 ht.1)) ((continuousOn_gL' hy_pos ha0).intervalIntegrable_of_Icc hay),gL_mid hy_pos hδ0,gL_left hy_pos hδ0,sub_zero]
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have hR_norm:‖∫ t in y..b,E1 t*(gR' y δ t:ℂ)‖≤Emax*(1/(δ*y)):=by
   have hi1:IntervalIntegrable (fun t=>‖E1 t*(gR' y δ t:ℂ)‖) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos))).norm.intervalIntegrable_of_Icc hyb
   have hi2:IntervalIntegrable (fun t=>Emax*(-gR' y δ t)) volume y b := (continuousOn_const.mul (continuousOn_gR' hy_pos hy_pos).neg).intervalIntegrable_of_Icc hyb
   have h1:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) hyb (f:=fun t=>E1 t*(gR' y δ t:ℂ))
   have h2:∫ t in y..b,‖E1 t*(gR' y δ t:ℂ)‖≤∫ t in y..b,Emax*(-gR' y δ t):=by
    refine intervalIntegral.integral_mono_on hyb hi1 hi2 fun t ht=>?_
    have hgnp:=gR'_nonpos hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1) ht.2;rw[norm_mul,Complex.norm_real,Real.norm_of_nonpos hgnp];exact mul_le_mul_of_nonneg_right (hE1_bnd t ⟨hay.trans ht.1,ht.2⟩) (by linarith only[hgnp])
   have h3:∫ t in y..b,-gR' y δ t=1/(δ*y):=by
    rw[intervalIntegral.integral_neg,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=gR y δ) (fun t ht=>by rw[Set.uIcc_of_le hyb] at ht;exact hasDerivAt_gR hy_pos hδ0 (lt_of_lt_of_le hy_pos ht.1)) ((continuousOn_gR' hy_pos hy_pos).intervalIntegrable_of_Icc hyb),gR_right hy_pos hδ0,gR_mid hy_pos hδ0]
    ring
   rw[intervalIntegral.integral_const_mul,h3] at h2;exact h1.trans h2
  have htri:‖-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))‖ ≤ Emax*(2/(δ*y)):=by
   have h1:=norm_sub_le (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))) (∫ t in y..b,E1 t*(gR' y δ t:ℂ));rw[norm_neg] at h1;have h2:Emax*(1/(δ*y))+Emax*(1/(δ*y))=Emax*(2/(δ*y)):=by ring
   linarith only[h1,h2,hL_norm,hR_norm]
  refine htri.trans ?_;have halg:Emax*(2/(δ*y)) = 8*rexp δ/δ+4*rexp (2*δ)*(2*Real.log y+5)/(δ*y):=by
   dsimp [Emax,b,T];rw[mul_pow,show Real.log (y^2)=2*Real.log y by rw[Real.log_pow];norm_num, show (rexp δ)^2=rexp (2*δ) by rw[← Real.exp_nat_mul];norm_num]
   field_simp[hδ0.ne',hy_pos.ne'];ring
  rw[halg];linarith only[ibp_tail_le_one hx hδ_lo hδ_hi hy_lo hy_hi]
 have hre_Z:∀ ρ∈Z,ρ.re=1/2:=fun ρ hρ=>by
  have hmem:=(hZ_mem ρ).mp hρ;exact re_eq_half_of_rh_zero (hRH:=hRH) hmem.1 hmem.2.1 hmem.2.2.2
 let term:ℂ→ℂ:=fun ρ =>
  ((analyticOrderNatAt riemannZeta ρ:ℕ):ℂ)*(y:ℂ)^ρ*mellinKernel δ ρ/ρ
 let w0:ℂ→ℝ:=fun ρ =>
  (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖
 have hZ_norm:‖∑ ρ∈Z,term ρ‖ ≤ √y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)):=by
  have hnorm_term:∀ ρ∈Z,‖term ρ‖=√y*w0 ρ:=fun ρ hρ=>by
   have hyz:=norm_cpow_of_re_eq_half hy_pos (hre_Z ρ hρ);dsimp [term,w0];rw[norm_div,norm_mul,norm_mul,Complex.norm_natCast,hyz];ring
  have hw2:∀ ρ∈Z,14 < |ρ.im|→|ρ.im|≤U → w0 ρ≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by
   intro ρ hρ hgt _;have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).1;have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le (by linarith only[hgt]) (Complex.abs_im_le_norm ρ)
   dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/‖ρ‖)):=by ring
    _≤(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)*(1/|ρ.im|)):=by gcongr
    _=(1+δ^2/32)*((analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|):=by ring
  have hw3:∀ ρ∈Z,U < |ρ.im|→|ρ.im|≤T → w0 ρ≤(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by
   intro ρ hρ hU' _;have him:0 < |ρ.im|:=by linarith only[hU',hU20]
   have hm:=(mellinKernel_bound_half hδ0 hδ12 (hre_Z ρ hρ)).2 him;have hUeq:4/δ^2=U^2:=by dsimp [U];ring
   have hm':‖mellinKernel δ ρ‖≤(1+δ^2/8)*U^2/|ρ.im|^2:=by
    refine hm.trans ?_;have h1:4*(1+δ^2/8)/(δ^2*‖ρ‖^2)=(1+δ^2/8)*U^2/‖ρ‖^2:=by rw[← hUeq];ring
    rw[h1];gcongr;exact Complex.abs_im_le_norm ρ
   have hinv:1/‖ρ‖≤1/|ρ.im|:=one_div_le_one_div_of_le him (Complex.abs_im_le_norm ρ);dsimp [w0]
   calc (analyticOrderNatAt riemannZeta ρ:ℝ)*‖mellinKernel δ ρ‖/‖ρ‖ = ‖mellinKernel δ ρ‖*(1/‖ρ‖)*(analyticOrderNatAt riemannZeta ρ:ℝ):=by ring
    _≤((1+δ^2/8)*U^2/|ρ.im|^2)*(1/|ρ.im|)*(analyticOrderNatAt riemannZeta ρ:ℝ) := mul_le_mul_of_nonneg_right (mul_le_mul hm' hinv (by positivity) (by positivity)) (Nat.cast_nonneg _)
    _=(1+δ^2/8)*(U^2*(analyticOrderNatAt riemannZeta ρ:ℝ)/|ρ.im|^3):=by ring
  have htail:=zeta_zero_sum_above_14 hRH hU20 hUT (by positivity) (by linarith only[sq_nonneg δ]) Z hZ_mem w0 hw2 hw3
  have htiny:U^2*zetaNUpper T/T^3≤0.002:=by
   have hTpos:0<T:=by linarith only[hT3]
   have hlogT_le:Real.log T≤T:=(Real.log_le_sub_one_of_pos hTpos).trans (by linarith only[hTpos])
   have hlog2:Real.log (T/(2*π*rexp 1))≤Real.log T := Real.log_le_log (by positivity) (div_le_self hTpos.le (by nlinarith only[Real.pi_gt_three,Real.exp_one_gt_d9]))
   have hlog_div_nn:0≤Real.log (T/(2*π*rexp 1)):=by
    refine Real.log_nonneg ?_;rw[one_le_div (by positivity)]
    have hp:=Real.pi_lt_d2;have he:=Real.exp_one_lt_d9;have hT20:20≤T:=hU20.trans hUT;nlinarith only[hp,he,Real.pi_pos,Real.exp_pos 1,hT20]
   have hlogT_nn:0≤Real.log T:=Real.log_nonneg (by linarith only[hT3])
   have hNU_nn:0≤zetaNUpper T:=by unfold zetaNUpper;positivity
   have hNU_le:zetaNUpper T≤T^2:=by
    unfold zetaNUpper;have h1:(T/π)*Real.log (T/(2*π*rexp 1))≤T*T/3:=by
     have:T/π≤T/3:=div_le_div_of_nonneg_left hTpos.le (by norm_num) Real.pi_gt_three.le
     calc (T/π)*Real.log (T/(2*π*rexp 1)) ≤ (T/3)*T:=mul_le_mul this (hlog2.trans hlogT_le) hlog_div_nn (by positivity)
      _=T*T/3:=by ring
    have hT20:20≤T:=hU20.trans hUT;nlinarith only[h1,hlogT_le,hT20]
   have hU2_le:U^2≤x:=by
    calc U^2≤(√x)^2:=pow_le_pow_left₀ (by positivity) hU_le_sx 2
     _=x:=Real.sq_sqrt hx0.le
   calc U^2*zetaNUpper T/T^3 ≤ x*T^2/T^3:=div_le_div_of_nonneg_right (mul_le_mul hU2_le hNU_le hNU_nn hx0.le) (by positivity)
    _=x/T:=by field_simp[hTpos.ne']
    _≤0.002:=by rw[div_le_iff₀ hTpos];dsimp [T];nlinarith only[hx,hy_ge,hy_lo,hexp_neg]
  calc ‖∑ ρ∈Z,term ρ‖ ≤ ∑ ρ∈Z,‖term ρ‖:=norm_sum_le _ _
   _=√y*∑ ρ∈Z,w0 ρ:=by
     rw[Finset.mul_sum];exact Finset.sum_congr rfl hnorm_term
   _≤√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+U^2*zetaNUpper T/T^3)) := mul_le_mul_of_nonneg_left htail (Real.sqrt_nonneg _)
   _≤_:=by gcongr
 have hS_zeta_ibp:(S_zeta:ℂ) = -(∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ)) - (∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ)):=by
  have h1:=smoothPsi_eq_ibp_psi1 hy_pos hδ0;change S_zeta=_ at h1;rw[h1];push_cast;rw[show ((∫ t in a..y,psi1 t*gL' y δ t:ℝ):ℂ)=∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl, show ((∫ t in y..b,psi1 t*gR' y δ t:ℝ):ℂ)=∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) by
     rw[← intervalIntegral.integral_ofReal];congr 1;ext t;push_cast;rfl]
 have hdiff_complex:(S_zeta:ℂ)-((y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ) = -(∑ ρ∈Z,term ρ) + (-(∫ t in a..y,E1 t*(gL' y δ t:ℂ))-(∫ t in y..b,E1 t*(gR' y δ t:ℂ))):=by
  have hL_split:∫ t in a..y,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (∫ t in a..y,M_term t*(gL' y δ t:ℂ)) - (∫ t in a..y,Z_term t*(gL' y δ t:ℂ)) + (∫ t in a..y,E1 t*(gL' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gL' y δ t:ℂ) = (M_term t*(gL' y δ t:ℂ)-Z_term t*(gL' y δ t:ℂ))+E1 t*(gL' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgL':ContinuousOn (fun t:ℝ=>(gL' y δ t:ℂ)) (Set.Icc a y) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gL' hy_pos ha0)
   have iM:IntervalIntegrable (fun t=>M_term t*(gL' y δ t:ℂ)) volume a y := ((hM_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gL' y δ t:ℂ)) volume a y := ((hZ_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   have iE:IntervalIntegrable (fun t=>E1 t*(gL' y δ t:ℂ)) volume a y := ((hE1_cont.mono (Set.Icc_subset_Icc_right hyb)).mul hgL').intervalIntegrable_of_Icc hay
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  have hR_split:∫ t in y..b,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (∫ t in y..b,M_term t*(gR' y δ t:ℂ)) - (∫ t in y..b,Z_term t*(gR' y δ t:ℂ)) + (∫ t in y..b,E1 t*(gR' y δ t:ℂ)):=by
   have h1:∀ t,(psi1 t:ℂ)*(gR' y δ t:ℂ) = (M_term t*(gR' y δ t:ℂ)-Z_term t*(gR' y δ t:ℂ))+E1 t*(gR' y δ t:ℂ):=fun t=>by
    dsimp [E1];ring
   have hgR':ContinuousOn (fun t:ℝ=>(gR' y δ t:ℂ)) (Set.Icc y b) := Complex.continuous_ofReal.comp_continuousOn (continuousOn_gR' hy_pos hy_pos)
   have iM:IntervalIntegrable (fun t=>M_term t*(gR' y δ t:ℂ)) volume y b := ((hM_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iZ:IntervalIntegrable (fun t=>Z_term t*(gR' y δ t:ℂ)) volume y b := ((hZ_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   have iE:IntervalIntegrable (fun t=>E1 t*(gR' y δ t:ℂ)) volume y b := ((hE1_cont.mono (Set.Icc_subset_Icc_left hay)).mul hgR').intervalIntegrable_of_Icc hyb
   rw[intervalIntegral.integral_congr fun t _=>h1 t, intervalIntegral.integral_add (iM.sub iZ) iE,intervalIntegral.integral_sub iM iZ]
  rw[hS_zeta_ibp,hL_split,hR_split];linear_combination hM_ibp-hZ_ibp
 have hS_zeta_err:|S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2|≤E_zeta:=by
  have hnorm:‖((S_zeta-y*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:ℝ):ℂ)‖≤E_zeta:=by
   rw[Complex.ofReal_sub,hdiff_complex];refine (norm_add_le _ _).trans ?_;rw[norm_neg];dsimp [E_zeta];linarith only[hZ_norm,hE1_ibp]
  rw[Complex.norm_real,Real.norm_eq_abs] at hnorm;exact hnorm
 rcases abs_le.mp hS_zeta_err with ⟨hlo,hhi⟩;exact ⟨by linarith only[hlo,hS_diff],by linarith only[hhi,hS_le]⟩
end ModSixteenZetaIBP
end
end

section
/- Selected analytic support from the published Task1bf54398 (Apache-2.0). -/
noncomputable section
namespace ModSixteenLowFinal
open Complex
theorem prim_ne_one {n:ℕ} [NeZero n] {χ:DirichletCharacter ℂ n} (hc:χ.conductor≠1) [NeZero χ.conductor]:χ.primitiveCharacter≠1:=by
 intro h;have h1:=χ.primitiveCharacter_isPrimitive;rw[h,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at h1;exact hc h1.symm
end ModSixteenLowFinal
namespace ModSixteenRoute

open Classical
open Real Complex Finset
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenSharpTail
open ModSixteenZetaIBP

lemma psiAP_nat_eq_range (x1 x2 x3:ℕ) : psiAP (x3:ℝ) x1 x2 = ∑ x11∈Finset.range (x3+1) with x11 % x1=x2 % x1,ArithmeticFunction.vonMangoldt x11:=by
 unfold psiAP;rw[Nat.floor_natCast];have hsub:(Finset.Icc 1 x3).filter (fun n=>Nat.ModEq x1 n x2) ⊆ (Finset.range (x3+1)).filter (fun n=>n % x1=x2 % x1):=by
  intro n hn;obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;obtain ⟨_,hle⟩:=Finset.mem_Icc.mp hmem;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hmod⟩
 refine Finset.sum_subset hsub fun n hn hnot=>?_
 obtain ⟨hmem,hmod⟩:=Finset.mem_filter.mp hn;have hlt:n<x3+1:=Finset.mem_range.mp hmem;have hn0:n=0:=by
  by_contra hne;exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hmod⟩)
 subst hn0;simp
lemma log_ge_nine_of_ge_20000 {U:ℝ} (hU:20000≤U):(9:ℝ)≤Real.log U:=by
 have h9:rexp 9≤(2.7183:ℝ)^9:=by
  rw[show (9:ℝ)=(9:ℕ)*1 by norm_num,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith[Real.exp_one_lt_d9]) 9
 have h20:(2.7183:ℝ)^9≤20000:=by norm_num
 calc (9:ℝ)=Real.log (rexp 9):=(Real.log_exp 9).symm
  _≤Real.log U:=Real.log_le_log (Real.exp_pos 9) (by linarith)
lemma log_le_three_of_le_14 {v:ℝ} (hv0:0<v) (hv14:v≤14):Real.log v≤3:=by
 have h14:(14:ℝ)≤rexp 3:=by
  have he:=Real.exp_one_gt_d9;rw[show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(2.718:ℝ)^3≤(rexp 1)^3:=pow_le_pow_left₀ (by norm_num) (by linarith) 3
  linarith[show (14:ℝ)≤(2.718:ℝ)^3 by norm_num]
 calc Real.log v≤Real.log (rexp 3):=Real.log_le_log hv0 (hv14.trans h14)
  _=3:=Real.log_exp 3
lemma log_ge_two_of_ge_14:(2:ℝ)≤Real.log 14:=by
 have h14:rexp 2≤14:=by
  have he:=Real.exp_one_lt_d9;rw[show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
  have hpow:(rexp 1)^2≤(2.719:ℝ)^2:=pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
  linarith[show (2.719:ℝ)^2≤14 by norm_num]
 calc (2:ℝ)=Real.log (rexp 2):=(Real.log_exp 2).symm
  _≤Real.log 14:=Real.log_le_log (Real.exp_pos 2) h14
lemma zetaTailPart2_nonneg {U:ℝ} (hU:20000≤U):0≤zetaTailPart2 14 U:=by
 unfold zetaTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hl14_lo:=log_ge_two_of_ge_14;have hl14_hi:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK]
 have hmul:-3*(Real.log U-Real.log 14) ≤ Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hl14_hi])
 have hquad:0≤-3*(Real.log U-Real.log 14)+((Real.log U)^2-(Real.log 14)^2)/2:=by
  nlinarith only[hlU,hl14_lo,hl14_hi]
 have h1:0≤(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 linarith only[h1,hl14_lo]
lemma zetaSumPart3_nonneg {U:ℝ} (hU:20000≤U):0≤zetaSumPart3 U:=by
 unfold zetaSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have h1:0≤Real.log (1/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(11.75+0.4*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
lemma zeroTailPart2_nonneg_gen {q:ℕ} (hq:2≤q) {T₀ U:ℝ} (hT2:2≤T₀) (hT8:T₀≤8) (hU:20000≤U) : 0≤zeroTailPart2 q T₀ U 0:=by
 unfold zeroTailPart2;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hlT_lo:(0.693:ℝ)≤Real.log T₀:=by
  have:Real.log 2≤Real.log T₀:=Real.log_le_log (by norm_num) hT2
  linarith only[this,Real.log_two_gt_d9]
 have hlT_hi:Real.log T₀≤3:=log_le_three_of_le_14 (by linarith only[hT2]) (by linarith only[hT8])
 have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hdiv:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK]
 have hmul:-3*(Real.log U-Real.log T₀) ≤ Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) := mul_le_mul_of_nonneg_right hdiv (by linarith only[hlU,hlT_hi])
 have hquad:0≤-3*(Real.log U-Real.log T₀)+((Real.log U)^2-(Real.log T₀)^2)/2:=by
  nlinarith only[hlU,hlT_lo,hlT_hi]
 have h1:0≤(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T₀) + ((Real.log U)^2-(Real.log T₀)^2)/2) := mul_nonneg (by positivity) (by linarith only[hmul,hquad])
 have h2:0≤(0.35*Real.log (q:ℝ)+6.5)/T₀:=div_nonneg (by linarith only[hq1]) (by linarith only[hT2])
 have h3:0≤0.35*(1+Real.log T₀)/T₀:=div_nonneg (by linarith only[hlT_lo]) (by linarith only[hT2])
 rw[zero_div,sub_zero];linarith only[h1,h2,h3]
lemma zeroSumPart3_nonneg_gen {q:ℕ} (hq:2≤q) {U:ℝ} (hU:20000≤U) : 0≤zeroSumPart3 q U:=by
 unfold zeroSumPart3;have hK:=log_two_pi_e_bounds.2;have hlU:=log_ge_nine_of_ge_20000 hU;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq1:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have h1:0≤Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2:=by
  rw[Real.log_div hqpos.ne' (by positivity)];linarith only[hq1,hK,hlU]
 have h2:0≤(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) := mul_nonneg (by positivity) h1
 have h3:0≤(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U:=by
  have:0<U:=by linarith only[hU]
  have:0≤Real.log U:=by linarith only[hlU]
  positivity
 linarith only[h2,h3]
noncomputable def zetaTerm (x:ℝ) (c:ℕ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/(c:ℝ) + (1+2*(Real.log x+2*δ))/√x
noncomputable def chiTerm (x:ℝ) (c:ℕ) (q:ℕ) (T₀:ℝ):ℝ := let δ:ℝ:=(c:ℝ)/√x
 let U:ℝ:=2/δ;rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012 + 7*(Real.log x+2*δ))/√x
noncomputable def chiTermP (x:ℝ) (c q:ℕ) (T₀ P:ℝ):ℝ := chiTerm x c q T₀+rexp ((c:ℝ)/√x/2)*(1+((c:ℝ)/√x)^2/32)*P
set_option maxHeartbeats 1000000 in
theorem psi_err (hGRH:GRHHyp) {d a c:ℕ} [NeZero d] (hd3:3≤d) (hd16:d≤16) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hx:300000000000≤x) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) : let ph:ℝ:=(d.totient:ℝ)
  |psiAP x d a-x/ph|/√x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x) + zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/ph:=by
 intro ph;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(547722:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hc2R:(2:ℝ)≤(c:ℝ):=by exact_mod_cast hc2
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hc0:(0:ℝ)<(c:ℝ):=by linarith only[hc2R]
 set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_lo:2/√x≤δ:=div_le_div_of_nonneg_right hc2R hsx_pos.le;have hδ_hi:δ≤32/√x:=div_le_div_of_nonneg_right hc32R hsx_pos.le;have hδ_small:δ≤1/10000:=by
  have:32/√x≤32/547722:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hU_ge:20000≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hph_ge2:(2:ℝ)≤ph:=by dsimp [ph];exact_mod_cast totient_ge_two_of_three_le hd3
 have hph_pos:0<ph:=by linarith only[hph_ge2]
 have hd_lt_sx:(d:ℝ)<√x:=by
  have:(d:ℝ)≤16:=by exact_mod_cast hd16
  linarith only[this,hsx_ge]
 have hω:(d.primeFactors.card:ℝ)≤2:=by exact_mod_cast hpf
 have hlog_expy:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → Real.log (rexp δ*y)≤Real.log x+2*δ:=by
  intro y _ hy_hi;have h1:rexp δ*y≤x*rexp (2*δ):=by
   calc rexp δ*y≤rexp δ*(x*rexp δ):=mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
    _=x*(rexp δ*rexp δ):=by ring
    _=x*rexp (2*δ):=by rw[← Real.exp_add];ring_nf
  have hy0:0<y:=lt_of_lt_of_le (by positivity) ‹x*rexp (-δ)≤y›
  calc Real.log (rexp δ*y)≤Real.log (x*rexp (2*δ)) := Real.log_le_log (by positivity) h1
   _=Real.log x+2*δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
 have hsqy_le:∀ y:ℝ,y≤x*rexp δ→√y≤√x*rexp (δ/2):=by
  intro y hy_hi
  calc √y≤√(x*rexp δ):=Real.sqrt_le_sqrt hy_hi
   _=√x*√(rexp δ):=Real.sqrt_mul hx0.le _
   _=√x*rexp (δ/2):=by rw[← Real.exp_half δ]
 have hnonprinc_bnd:∀ (y:ℝ),x*rexp (-δ)≤y→y≤x*rexp δ → ∀ (χ:DirichletCharacter ℂ d),χ≠1 → ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
  intro y hy_lo hy_hi χ hχ1;set q:=χ.conductor;have:NeZero q:=⟨χ.conductor_ne_zero⟩;have hq2:2≤q:=two_le_conductor_of_ne_one χ hχ1;have hq_le_d:q≤d:=Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hq_lt_sx:(q:ℝ)<√x:=lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt_sx
  set χq:=χ.primitiveCharacter;have hχq:χq.IsPrimitive:=χ.primitiveCharacter_isPrimitive;have hagree:∀ n:ℕ,Nat.Coprime n d→χ (n:ZMod d)=χq (n:ZMod q):=fun n hn=>by
   dsimp [χq];simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have heuler:=smoothed_euler_loss χ χq hagree hy2 hδ0;set T₀:ℝ:=TH χ;have hT2:2≤T₀:=hT2 χ;have hT8:T₀≤8:=hT8 χ;obtain ⟨Zlow,hZlow_mem,hprim_bnd⟩:=primitiveCharacter_smooth_split_bound hGRH hq2 χq hχq (by linarith only[hx]:(340000:ℝ)≤x) hq_lt_sx hδ_lo hδ_hi hy_lo hy_hi hT2 (by linarith only[hT8,hU_ge]:T₀≤2/δ) (fun Z _=>Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)
  have hterm:∀ z∈Zlow,‖((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖):=by
   intro z hz;have hy0:0<y:=by linarith only[hy2]
   obtain ⟨hre0,hre1,-,hzero⟩:=(hZlow_mem z).mp hz;have hre:z.re=1/2:=zero_re_eq_half hGRH χq hχq hre0 hre1 hzero;have hyz:‖(y:ℂ)^z‖=√y:=by
    rw[Complex.norm_cpow_eq_rpow_re_of_pos hy0,hre,Real.sqrt_eq_rpow]
   have hk:=(mellinKernel_bound_half hδ0 (by linarith only[hδ_small]) hre).1
   rw[norm_div,norm_mul,norm_mul,hyz,Complex.norm_natCast]
   calc (analyticOrderNatAt χq.LFunction z:ℝ)*√y*‖mellinKernel δ z‖/‖z‖ ≤ (analyticOrderNatAt χq.LFunction z:ℝ)*√y*(1+δ^2/32)/‖z‖:=by
         gcongr
    _=_:=by ring
  have hlowb:‖∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32)*PN χ := calc _≤∑ z∈Zlow,√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _=√y*(1+δ^2/32) * ∑ z∈Zlow,(analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖:=by rw[Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (hlow χ hχ1 Zlow inferInstance hZlow_mem) (by positivity)
  have hztail_le:U^2*nUpper q (x^2)/(x^2)^3≤0.002:=by
   have hqm1:1≤qmaxNat d:=by unfold qmaxNat;split_ifs<;>omega
   have hqm_d:qmaxNat d≤d:=by unfold qmaxNat;split_ifs<;>omega
   have hq_qm:q≤qmaxNat d:=conductor_le_qmaxNat hd3 χ;have hmono:nUpper q (x^2)≤nUpper (qmaxNat d) (x^2):=by
    unfold nUpper;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
    have hqdR:(q:ℝ)≤(qmaxNat d:ℝ):=by exact_mod_cast hq_qm
    have h1:Real.log ((q:ℝ)*x^2/(2*π*rexp 1)) ≤ Real.log ((qmaxNat d:ℝ)*x^2/(2*π*rexp 1)) := Real.log_le_log (by positivity) (by gcongr)
    have h2:Real.log ((q:ℝ)*x^2)≤Real.log ((qmaxNat d:ℝ)*x^2) := Real.log_le_log (by positivity) (by gcongr)
    nlinarith[div_nonneg (sq_nonneg x) Real.pi_pos.le]
   have h2:=primitiveCharacter_zero_tail hqm1 hqm_d (by linarith only[hx]:(340000:ℝ)≤x) hd_lt_sx hδ0 hδ_lo
   have h3:U^2*nUpper q (x^2)/(x^2)^3≤U^2*nUpper (qmaxNat d) (x^2)/(x^2)^3:=by gcongr
   dsimp only[U] at h3 ⊢;linarith only[h3,h2]
  have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hsum_nn:0≤(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
   have hp2_nn:=zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge;have hp3_nn:=zeroSumPart3_nonneg_gen hq2 hU_ge;positivity
  have htri:‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) - (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q))‖ + ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)‖:=by
   set A:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d);set B:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
   calc ‖A‖=‖(A-B)+B‖:=by ring_nf
    _≤‖A-B‖+‖B‖:=norm_add_le _ _
  have hsqrt_part:√y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3)) ≤ √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))):=by
   have hmid:(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/32)*zeroTailPart2 q T₀ U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
    have hb:(1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/8)*(zeroSumPart3 q U+0.002) := mul_le_mul_of_nonneg_left (by linarith only[hztail_le]) (by positivity)
    linarith only[hb]
   calc √y*_ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _≤(√x*rexp (δ/2))*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
    _=_:=by ring
  have hchi_eq:√x*chiTermP x c q T₀ (PN χ) = √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ)) + √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   unfold chiTermP chiTerm;dsimp only[δ,U];field_simp[hsx_pos.ne']
  have hpen:√y*(1+δ^2/32)*PN χ ≤ √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   have:=hsqy_le y hy_hi;have:=hPN χ;gcongr
  have hsplit:=norm_sub_le ((∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z) (∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z);rw[add_sub_cancel_right] at hsplit;rw[hchi_eq];linarith only[htri,heuler,heuler2,hprim_bnd,hsqrt_part,hlowb,hpen,hsplit]
 set S_np:ℝ:=∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ);have horth_diff:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → let S_ap:ℝ:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else 0
   let S_pr:ℝ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
   |ph*S_ap-S_pr|≤√x*S_np:=by
  intro y hy_lo hy_hi S_ap S_pr;have horth:=smooth_orthogonality ha y δ;have hre_lhs:((d.totient:ℂ) * (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)).re=ph*S_ap:=by
   have hcast:(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)=((S_ap:ℝ):ℂ):=by
    dsimp [S_ap];rw[Complex.ofReal_sum];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>simp
   rw[hcast,show (d.totient:ℂ)=((ph:ℝ):ℂ) from (Complex.ofReal_natCast d.totient).symm, ← Complex.ofReal_mul,Complex.ofReal_re]
  have hsplit:(∑ χ:DirichletCharacter ℂ d,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) = (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)) + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d):=by
   rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (1:DirichletCharacter ℂ d))];congr 1;have hunit:IsUnit (a:ZMod d)⁻¹:=by
    obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a d).mpr ha;rw[← hu,ZMod.inv_coe_unit];exact (u⁻¹).isUnit
   rw[MulChar.one_apply hunit,one_mul]
  have hsub_eq:ph*S_ap-S_pr = (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re:=by
   have hre:=congrArg Complex.re horth;rw[hre_lhs,hsplit,Complex.add_re] at hre;dsimp [S_pr];linarith only[hre]
  rw[hsub_eq];refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, ‖χ (a:ZMod d)⁻¹*∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
        refine Finset.sum_le_sum fun χ hχ=>?_
        rw[norm_mul];have h1:‖χ (a:ZMod d)⁻¹‖≤1:=χ.norm_le_one _;have h2:=hnonprinc_bnd y hy_lo hy_hi χ (Finset.ne_of_mem_erase hχ)
        calc ‖χ (a:ZMod d)⁻¹‖*_≤1*_:=mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _=_:=one_mul _
      _≤√x*chiTermP x c χ.conductor (TH χ) (PN χ):=h2
   _=√x*S_np:=by rw[← Finset.mul_sum]
 have hpr_err_le:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → √y*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+(d.primeFactors.card:ℝ)*Real.log (rexp δ*y) ≤ √x*zetaTerm x c:=by
  intro y hy_lo hy_hi;have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have hsum_nn:0≤(1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002):=by
   have hp2_nn:=zetaTailPart2_nonneg hU_ge;have hp3_nn:=zetaSumPart3_nonneg hU_ge;positivity
  have hsq_bnd:√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn;have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hzeta_eq:√x*zetaTerm x c = √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+2*(Real.log x+2*δ):=by
   unfold zetaTerm;dsimp only[δ,U];field_simp[hc0.ne',hsx_pos.ne'];ring
  rw[hzeta_eq];linarith only[hsq_bnd,heuler2]
 obtain ⟨hsand_lo,hsand_hi⟩:=smoothPhi_ap_sandwich (by linarith only[hx]:(2:ℝ)≤x) hδ0 d a
 have hy_lo_le_hi:x*rexp (-δ)≤x*rexp δ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only[hδ0])) hx0.le
 have hpr_lo:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi le_rfl hy_lo_le_hi).1
 have hpr_hi:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi hy_lo_le_hi le_rfl).2
 have hpr_err_lo:=hpr_err_le (x*rexp (-δ)) le_rfl hy_lo_le_hi;have hpr_err_hi:=hpr_err_le (x*rexp δ) hy_lo_le_hi le_rfl;have horth_lo:=horth_diff (x*rexp (-δ)) le_rfl hy_lo_le_hi;have horth_hi:=horth_diff (x*rexp δ) hy_lo_le_hi le_rfl;have hsinh_ge1:1≤((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:=by
  have h:=sinh_div_sq_ge_one (show 0<δ/2 by linarith only[hδ0])
  simpa[show 2*(δ/2)=δ by ring] using h
 have hsinh_le:((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ^2/8:=by
  have h:=sinh_div_sq_le (show 0<δ/2 by linarith only[hδ0]) (by linarith only[hδ_small])
  simpa[show 2*(δ/2)=δ by ring,show (δ/2)^2/2=δ^2/8 by ring] using h
 have hexp_ub:rexp δ≤1+δ+δ^2:=by
  linarith only[exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only[hδ_small]:δ≤1/2)]
 have hshift_hi:(x*rexp δ)*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-x ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have hprod:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ+2*δ^2:=by
   have h1:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤(1+δ+δ^2)*(1+δ^2/8) := mul_le_mul hexp_ub hsinh_le (by positivity) (by positivity)
   have hδ3:δ^3≤δ^2:=by nlinarith only[hδ0,hδ_small]
   have hδ4:δ^4≤δ^2:=by nlinarith only[hδ0,hδ_small,hδ3]
   nlinarith only[h1,hδ0,hδ_small,hδ3,hδ4]
  have hdx:(δ+2*δ^2)*x=((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hxm:x*(rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2)≤x*(1+δ+2*δ^2) := mul_le_mul_of_nonneg_left hprod hx0.le;rw[mul_assoc];linarith only[hxm,hdx]
 have hshift_lo:x-(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have h1:x*rexp (-δ)≤(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 := le_mul_of_one_le_right (by positivity) hsinh_ge1
  have h2:x-x*rexp (-δ)≤δ*x:=by
   have h3:=one_sub_exp_neg_le_of_nonneg (u:=δ);nlinarith only[h3,hx0]
  have hdx:δ*x=(c:ℝ)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hpos2:0≤(2*(c:ℝ)^2/√x)*√x:=by positivity
  linarith only[h1,h2,hdx,hpos2]
 have habs_ph:|ph*psiAP x d a-x| ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
  have hhi_psi:ph*psiAP x d a-x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*psiAP x d a≤ph*_:=mul_le_mul_of_nonneg_left hsand_hi hph_pos.le;have h2:=(abs_le.mp horth_hi).2;have heu_nn:0≤(d.primeFactors.card:ℝ)*Real.log (rexp δ*(x*rexp δ)):=by
    have he1:1≤rexp δ:=Real.one_le_exp hδ0.le;have hxe:1≤x*rexp δ:=by nlinarith only[hx,he1]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only[hxe,he1]))
   dsimp only[U] at hpr_err_hi;linarith only[h1,h2,hpr_hi,hpr_err_hi,hshift_hi,heu_nn]
  have hlo_psi:x-ph*psiAP x d a ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*_≤ph*psiAP x d a:=mul_le_mul_of_nonneg_left hsand_lo hph_pos.le;have h2:=(abs_le.mp horth_lo).1;dsimp only[U] at hpr_err_lo;linarith only[h1,h2,hpr_lo,hpr_err_lo,hshift_lo]
  rw[abs_le];constructor<;>linarith only[hhi_psi,hlo_psi]
 have hdiv:|psiAP x d a-x/ph|/√x=|ph*psiAP x d a-x|/(ph*√x):=by
  have heq:psiAP x d a-x/ph=(ph*psiAP x d a-x)/ph:=by field_simp[hph_pos.ne']
  rw[heq,abs_div,abs_of_pos hph_pos,div_div]
 rw[hdiv];have hrhs_eq : ((((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x)/(ph*√x) = (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)/ph:=by
  field_simp[hph_pos.ne',hsx_pos.ne']
 rw[← hrhs_eq];exact div_le_div_of_nonneg_right habs_ph (by positivity)
noncomputable def zetaTermBox (A B c:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let log14_lo:ℝ:=(logLo 14:ℝ)/1000000;let log14_hi:ℝ:=(logHi 14:ℝ)/1000000;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_d:ℝ:=1+d_hi+d_hi^2;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi) + (logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;let p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5) + (11.75+0.4*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + 8*exp_d/(c:ℝ)+(1+2*(logB_hi+2*d_hi))/sA_lo
noncomputable def chiTermBox (A B c q pT:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logQ_hi:ℝ:=(logHi q:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;let logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;let T0:ℝ:=(pT:ℝ)/10;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo
lemma logHi_le_28377 {q:ℕ} (hq2:2≤q) (hq10:q≤16) : (logHi q:ℝ)/1000000≤2.8377:=by
 interval_cases q<;>norm_num[logHi]
lemma zetaTerm_le_box {A B c:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) : zetaTerm x c≤zetaTermBox A B c:=by
 unfold zetaTerm zetaTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set log14_lo:ℝ:=(logLo 14:ℝ)/1000000;set log14_hi:ℝ:=(logHi 14:ℝ)/1000000;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_d:ℝ:=1+d_hi+d_hi^2;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlog14_lo:log14_lo≤Real.log 14:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).1
 have hlog14_hi:Real.log 14≤log14_hi:=by simpa using (logLo_le_log_le_logHi (by norm_num:1≤14)).2
 have hlog14_lo_nn:0≤log14_lo:=by dsimp [log14_lo];norm_num[logLo]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_d_le:rexp δ≤exp_d:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half hδ0.le hδ_half;dsimp [exp_d];nlinarith only[h1,hδ0,hδ_le]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlog1K:Real.log (1/(2*π*rexp 1))≤-2.8377:=by
  rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hl14_hi3:Real.log 14≤3:=log_le_three_of_le_14 (by norm_num) le_rfl
 set p2:ℝ:=(1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) + 11.75/14+0.4*(1+log14_hi)/14;have hp2_bnd:zetaTailPart2 14 U≤p2:=by
  unfold zetaTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log 14:=by linarith only[hU20,hl14_hi3]
  have hprod_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) ≤ (-2.8377)*(logU_lo-log14_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlog1K hlogU_sub_nn;have h2:(-2.8377:ℝ)*(Real.log U-Real.log 14)≤(-2.8377)*(logU_lo-log14_hi):=by
    nlinarith only[hlogU_ge,hlog14_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log 14)^2)/2≤(logU_hi^2-log14_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:log14_lo^2≤(Real.log 14)^2:=by nlinarith only[hlog14_lo,hlog14_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2 ≤ (-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2:=by
   have hdiv:-3≤Real.log (1/(2*π*rexp 1)):=by
    rw[Real.log_div one_ne_zero (by positivity),Real.log_one];linarith only[hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hdiv hlogU_sub_nn;have hl14_lo2:=log_ge_two_of_ge_14;nlinarith only[hU20,hl14_lo2,hl14_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log (1/(2*π*rexp 1))*(Real.log U-Real.log 14) + ((Real.log U)^2-(Real.log 14)^2)/2) ≤ (1/3.1415)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((-2.8377)*(logU_lo-log14_hi)+(logU_hi^2-log14_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  linarith only[hfirst,hlog14_hi]
 set p3:ℝ:=(3/(2*3.1415))*(-2.8377+logU_hi+0.5)+(11.75+0.4*(logU_hi+1/3))/U_lo;have hp3_bnd:zetaSumPart3 U≤p3:=by
  unfold zetaSumPart3;dsimp [p3];have harg_le:Real.log (1/(2*π*rexp 1))+Real.log U+1/2≤-2.8377+logU_hi+0.5:=by
   linarith only[hlog1K,hlogU_le]
  have harg_nn:0≤-2.8377+logU_hi+0.5:=by linarith only[hU20,hlogU_le]
  have h1:(3/(2*π))*(Real.log (1/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(11.75+0.4*(Real.log U+1/3))/U≤(11.75+0.4*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hU20,hlogU_le]) (by linarith only[hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zetaTailPart2_nonneg hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zetaSumPart3_nonneg hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zetaTailPart2 14 U≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zetaSumPart3 U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have h8:8*rexp δ/(c:ℝ)≤8*exp_d/(c:ℝ) := div_le_div_of_nonneg_right (by linarith only[hexp_d_le]) hc0.le
 have htail:(1+2*(Real.log x+2*δ))/√x≤(1+2*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add (add_le_add hmain h8) htail
set_option maxHeartbeats 400000 in
lemma chiTerm_le_box {A B c q pT:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) (hq2:2≤q) (hq10:q≤16) (hpT20:20≤pT) (hpT80:pT≤80) (hpT_lo:logHi 10≤logLo pT) : chiTerm x c q ((pT:ℝ)/10)≤chiTermBox A B c q pT:=by
 unfold chiTerm chiTermBox;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logQ_hi:ℝ:=(logHi q:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;set logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;set T0:ℝ:=(pT:ℝ)/10;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlogQ_hi:Real.log (q:ℝ)≤logQ_hi:=(logLo_le_log_le_logHi (by omega:1≤q)).2
 have hlogQ_lt:logQ_hi≤2.8377:=logHi_le_28377 hq2 hq10;have hq_pos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq_log_nn:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hT2:(2:ℝ)≤T0:=by
  dsimp [T0];have:(20:ℝ)≤(pT:ℝ):=by exact_mod_cast hpT20
  linarith only[this]
 have hT8:T0≤8:=by
  dsimp [T0];have:(pT:ℝ)≤80:=by exact_mod_cast hpT80
  linarith only[this]
 have hT_pos:0<T0:=by linarith only[hT2]
 have hlogT_eq:Real.log T0=Real.log (pT:ℝ)-Real.log (10:ℝ):=by
  dsimp [T0];exact Real.log_div (by exact_mod_cast (by omega:pT≠0)) (by norm_num)
 have hlogT_lo:logT_lo≤Real.log T0:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).1
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).2
  rw[hlogT_eq];dsimp [logT_lo];norm_num at h2;linarith only[h1,h2]
 have hlogT_hi:Real.log T0≤logT_hi:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).2
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).1
  rw[hlogT_eq];dsimp [logT_hi];norm_num at h2;linarith only[h1,h2]
 have hlogT_lo_nn:0≤logT_lo:=by
  dsimp [logT_lo];have:(logHi 10:ℝ)≤(logLo pT:ℝ):=by exact_mod_cast hpT_lo
  linarith only[this]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlogQ_neg:Real.log ((q:ℝ)/(2*π*rexp 1))≤logQ_hi-2.8377:=by
  rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hlogQ_hi,hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hlT_hi3:Real.log T0≤3:=log_le_three_of_le_14 hT_pos (by linarith only[hT8])
 set p2:ℝ:=(1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;have hp2_bnd:zeroTailPart2 q T0 U 0≤p2:=by
  unfold zeroTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log T0:=by linarith only[hU20,hlT_hi3]
  have hprod_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi):=by
   have h1:=mul_le_mul_of_nonneg_right hlogQ_neg hlogU_sub_nn;have h2:(logQ_hi-2.8377)*(Real.log U-Real.log T0)≤(logQ_hi-2.8377)*(logU_lo-logT_hi):=by
    nlinarith only[hlogQ_lt,hlogU_ge,hlogT_hi]
   exact h1.trans h2
  have hsq_le:((Real.log U)^2-(Real.log T0)^2)/2≤(logU_hi^2-logT_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:logT_lo^2≤(Real.log T0)^2:=by nlinarith only[hlogT_lo,hlogT_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2 ≤ (logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hd hlogU_sub_nn;have hlT_lo0:(0.693:ℝ)≤Real.log T0:=by
    have:=Real.log_le_log (by norm_num) hT2;linarith only[this,Real.log_two_gt_d9]
   nlinarith only[hU20,hlT_lo0,hlT_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2) ≤ (1/3.1415)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((logQ_hi-2.8377)*(logU_lo-logT_hi)+(logU_hi^2-logT_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  have hdiv1:(0.35*Real.log (q:ℝ)+6.5)/T0≤(0.35*logQ_hi+6.5)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogQ_hi]) hT_pos.le
  have hdiv2:0.35*(1+Real.log T0)/T0≤0.35*(1+logT_hi)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogT_hi]) hT_pos.le
  rw[zero_div,sub_zero];linarith only[hfirst,hdiv1,hdiv2]
 set p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;have hp3_bnd:zeroSumPart3 q U≤p3:=by
  unfold zeroSumPart3;dsimp [p3];have harg_le:Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2 ≤ logQ_hi-2.8377+logU_hi+0.5:=by linarith only[hlogQ_neg,hlogU_le]
  have harg_nn:0≤logQ_hi-2.8377+logU_hi+0.5:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   linarith only[hd,hU20,harg_le]
  have h1:(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(logQ_hi-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U ≤ (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hU20,hlogU_le]) (by linarith only[hlogQ_hi,hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zeroSumPart3_nonneg_gen hq2 hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T0 U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zeroTailPart2 q T0 U 0≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zeroSumPart3 q U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have htail:((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ))/√x ≤ ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogQ_hi,hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add hmain htail
end ModSixteenRoute

namespace ModSixteenAnalyticTail
open ModSixteenRoute Conjectures.Goldbach.GmUnsmoothPsiApAux
noncomputable def okBox (A B c φ:ℕ) (S:ℝ):Prop := (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S)/(φ:ℝ) ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))
end ModSixteenAnalyticTail

end
end

section
namespace RootsNineteen
open Real Complex Finset
noncomputable section

def z : ℂ := Complex.exp ((((Real.pi/9 : ℝ) : ℂ))*I)
def idx (n : ℕ) : Fin 18 := ⟨n % 18,Nat.mod_lt _ (by decide)⟩
def v (k : Fin 18) : ℂ := z^k.val
theorem primitive : IsPrimitiveRoot z 18 := by
  have h:=Complex.isPrimitiveRoot_exp 18 (by decide)
  have eq : z=Complex.exp (2*(Real.pi:ℂ)*I/(18:ℕ)) := by
    unfold z
    congr 1
    push_cast
    ring
  exact eq ▸ h

theorem powers (n : ℕ) : z^n=v (idx n) := by
  unfold v idx
  change z^n=z^(n % 18)
  rw [primitive.eq_orderOf]
  exact (pow_mod_orderOf z n).symm

theorem znorm : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem cubic_increases {x y : ℝ} (lx : 1/2≤x) (ly : 0.9≤y) (xy : x<y) :
    4*x^3-3*x<4*y^3-3*y := by
  have y2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.9) ly 2
  have p : 0<4*(y^2+x*y+x^2)-3 := by
    nlinarith only [y2,sq_nonneg x,mul_nonneg (by linarith only [lx] : 0≤x) (by linarith only [ly] : 0≤y)]
  nlinarith only [mul_pos (sub_pos.mpr xy) p]

theorem generator_bounds :
    0.939692620785 ≤ z.re ∧ z.re ≤ 0.939692620787 ∧
    0.34202014330 ≤ z.im ∧ z.im ≤ 0.34202014335 := by
  let α:=Real.pi/9
  have pos : 0≤α := by dsimp [α];positivity
  have lim : α≤Real.pi := by dsimp [α];linarith only [Real.pi_pos]
  have cpos : (1/2:ℝ)≤Real.cos α := by
    rw [←Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi pos (by linarith only [Real.pi_pos])
      (by dsimp [α];linarith only [Real.pi_pos])
  have sp:=Real.sin_nonneg_of_nonneg_of_le_pi pos lim
  have trip : 4*(Real.cos α)^3-3*Real.cos α=1/2 := by
    rw [←Real.cos_three_mul,show 3*α=Real.pi/3 by dsimp [α];ring,Real.cos_pi_div_three]
  have lo : 0.939692620785 ≤ Real.cos α := by
    by_contra! small
    have m:=cubic_increases cpos (show (0.9:ℝ)≤0.939692620785 by norm_num) small
    linarith only [m,trip,show 4*(0.939692620785:ℝ)^3-3*0.939692620785<1/2 by norm_num]
  have hi : Real.cos α ≤ 0.939692620787 := by
    by_contra! big
    have m:=cubic_increases (show (1/2:ℝ)≤0.939692620787 by norm_num) (by linarith : (0.9:ℝ)≤Real.cos α) big
    linarith only [m,trip,show 1/2<4*(0.939692620787:ℝ)^3-3*0.939692620787 by norm_num]
  have cs:=Real.sin_sq_add_cos_sq α
  have lo2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.939692620785) lo 2
  have hi2:=pow_le_pow_left₀ (by linarith only [lo] : 0≤Real.cos α) hi 2
  have sl : 0.34202014330≤Real.sin α := by
    nlinarith only [cs,hi2,sp,sq_nonneg (Real.sin α-0.34202014330)]
  have sh : Real.sin α≤0.34202014335 := by
    nlinarith only [cs,lo2,sp,sq_nonneg (Real.sin α-0.34202014335)]
  change _≤(Complex.exp ((α:ℂ)*I)).re ∧ _ ∧ _ ∧ _
  simpa only [z, Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] using (And.intro lo ⟨hi,sl,sh⟩)

def highInts (k : Fin 18) : ℤ × ℤ := ![(1000000000000,0),(939692620786,342020143326),(766044443119,642787609687),(500000000000,866025403784),(173648177667,984807753012),(-173648177667,984807753012),(-500000000000,866025403784),(-766044443119,642787609687),(-939692620786,342020143326),(-1000000000000,0),(-939692620786,-342020143326),(-766044443119,-642787609687),(-500000000000,-866025403784),(-173648177667,-984807753012),(173648177667,-984807753012),(500000000000,-866025403784),(766044443119,-642787609687),(939692620786,-342020143326)] k
def lowInts (k : Fin 18) : ℤ × ℤ := ![(1000000,0),(939693,342020),(766044,642788),(500000,866025),(173648,984808),(-173648,984808),(-500000,866025),(-766044,642788),(-939693,342020),(-1000000,0),(-939693,-342020),(-766044,-642788),(-500000,-866025),(-173648,-984808),(173648,-984808),(500000,-866025),(766044,-642788),(939693,-342020)] k
def ref (k : Fin 18) : ℂ := ⟨(highInts k).1/1000000000000,(highInts k).2/1000000000000⟩

private theorem generator_error : ‖z-ref 1‖≤1/10000000000 := by
  obtain ⟨a,b,c,d⟩:=generator_bounds
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,ref]
  have rr : |z.re-(ref 1).re|≤0.000000000004 := by
    rw [abs_le]; norm_num [ref,highInts]; constructor <;> linarith
  have ii : |z.im-(ref 1).im|≤0.00000000003 := by
    rw [abs_le]; norm_num [ref,highInts]; constructor <;> linarith
  change |z.re-(ref 1).re|+|z.im-(ref 1).im| ≤ _
  linarith

private theorem ref_norm (k : Fin 18) : ‖ref k‖≤2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases k <;> norm_num [ref,highInts]

private theorem ref_step (k : Fin 18) : ‖ref k*ref 1-ref (k+1)‖≤1/10000000000 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases k <;> norm_num [ref,highInts,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Fin.reduceFinMk]

theorem power_error (n : ℕ) : ‖z^n-ref (idx n)‖≤ (n:ℝ)/1000000000 := by
  induction n with
  | zero => norm_num [idx,ref,highInts,Complex.ext_iff]
  | succ n ih =>
    have nxt : idx (n+1)=idx n+1 := by apply Fin.ext;change (n+1) % 18=(n % 18+1) % 18;omega
    rw [pow_succ,nxt]
    calc _ = ‖(z^n-ref (idx n))*z + ref (idx n)*(z-ref 1)+(ref (idx n)*ref 1-ref (idx n+1))‖ := by congr 1;ring
         _ ≤ (‖(z^n-ref (idx n))*z‖+‖ref (idx n)*(z-ref 1)‖)+‖ref (idx n)*ref 1-ref (idx n+1)‖ :=
           (norm_add_le ..).trans (add_le_add (norm_add_le ..) (le_refl _))
         _ ≤ _ := by
           rw [norm_mul,norm_mul,znorm,mul_one]
           have m:=mul_le_mul (ref_norm (idx n)) generator_error (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
           have s:=ref_step (idx n)
           push_cast
           linarith

theorem approx (k : Fin 18) :
    |((lowInts k).1:ℝ)/1000000-(v k).re|≤1/1000000 ∧
    |((lowInts k).2:ℝ)/1000000-(v k).im|≤1/1000000 := by
  have eq : idx k.val=k := by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
  have err:=power_error k.val
  rw [eq] at err
  have ee : (k.val:ℝ)≤17 := by exact_mod_cast (show k.val≤17 by have:=k.isLt;omega)
  have re := (Complex.abs_re_le_norm (z^k.val-ref k)).trans err
  have im := (Complex.abs_im_le_norm (z^k.val-ref k)).trans err
  simp only [Complex.sub_re,Complex.sub_im,abs_le] at re im
  have ints : |((lowInts k).1:ℝ)/1000000-(ref k).re|≤0.0000006 ∧
      |((lowInts k).2:ℝ)/1000000-(ref k).im|≤0.0000006 := by
    fin_cases k <;> norm_num [ref,highInts,lowInts]
  rcases ints with ⟨x,y⟩
  simp only [v,abs_le] at x y ⊢
  constructor <;> constructor <;> linarith

def lg (r : ℕ) := ([0,0,1,13,2,16,14,6,3,8,17,12,15,5,7,11,4,10,9]:List ℕ).getD r 0
def table (k : Fin 18) := (List.range 19).map (fun r=>if r=0 then (0,0) else lowInts (idx (k.val*lg r)))
abbrev Ch := DirichletCharacter ℂ 19

theorem classify (χ : Ch) : ∃ k : Fin 18,χ (2:ZMod 19)=v k := by
  have h : χ (2:ZMod 19)^18=1 := by rw [←map_pow, show (2:ZMod 19)^18=1 by decide,map_one]
  obtain ⟨n,hn,e⟩:=primitive.eq_pow_of_pow_eq_one h
  exact ⟨idx n,by first | exact e.symm.trans (powers n) | exact e.trans (powers n)⟩

theorem binds {χ : Ch} {k : Fin 18} (e : χ (2:ZMod 19)=v k) :
    ∀ r < 19, |(((table k).getD r (0,0)).1:ℝ)/1000000 - (χ (r:ZMod 19)).re| ≤ 1/1000000 ∧
      |(((table k).getD r (0,0)).2:ℝ)/1000000 - (χ (r:ZMod 19)).im| ≤ 1/1000000 := by
  intro r hr
  by_cases zero : r=0
  · subst r
    have hz : χ (0:ZMod 19)=0 := (χ.apply_eq_zero_iff (0:ℤ)).2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    simp [table,List.getD,hz]
  have allResidues : ∀ r : Fin 19,r.val≠0 → (r.val:ZMod 19)=2^(lg r.val) := by decide
  have turn : χ (r:ZMod 19)=v (idx (k.val*lg r)) := by
    calc _ = χ (2:ZMod 19)^(lg r) := by rw [←map_pow];exact congrArg χ (allResidues ⟨r,hr⟩ zero)
         _ = z^(k.val*lg r) := by rw [e,pow_mul];rfl
         _ = _ := powers _
  have lookup : (table k).getD r (0,0)=lowInts (idx (k.val*lg r)) := by
    simp [table,List.getD,List.getElem?_map,List.getElem?_range,hr,zero]
  rw [turn,lookup]
  exact approx _

theorem gen_ext {χ ψ : Ch} (e : χ (2:ZMod 19)=ψ (2:ZMod 19)) : χ=ψ := by
  apply DFunLike.ext
  intro r
  by_cases zero : r=0
  · subst r
    have atZero (η : Ch) : η (0:ZMod 19)=0 := (η.apply_eq_zero_iff (0:ℤ)).2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    rw [atZero,atZero]
  have cover : ∀ r : ZMod 19,r≠0 → r=2^(lg r.val) := by decide
  calc χ r = χ (2:ZMod 19)^(lg r.val) := by rw [←map_pow];exact congrArg χ (cover r zero)
       _ = ψ r := by rw [e,←map_pow];exact congrArg ψ (cover r zero).symm

def label (χ : Ch) := Classical.choose (classify χ)
theorem mark (χ : Ch) : χ (2:ZMod 19)=v (label χ) := Classical.choose_spec (classify χ)
theorem inj : Function.Injective label := fun χ ψ e=>gen_ext ((mark χ).trans ((congrArg v e).trans (mark ψ).symm))
theorem label_nonzero {χ : Ch} (ne : χ≠1) : label χ≠0 := by
  intro h
  apply ne
  apply gen_ext
  rw [mark χ,h]
  change z^0=(1:Ch) ((2:ℕ):ZMod 19)
  rw [pow_zero]
  exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 2 19).mpr (by decide))).symm

end
end RootsNineteen
end

section
namespace Zero19Row8
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-939693,342020),(173648,-984808),(766044,-642788),(766044,642788),(173648,984808),(-500000,-866025),(-500000,866025),(-939693,-342020),(-939693,-342020),(-500000,866025),(-500000,-866025),(173648,984808),(766044,642788),(766044,-642788),(173648,-984808),(-939693,342020),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,8),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,8),(1000000,1500000,19,8),(1500000,1625000,57,20),(1625000,1750000,57,20),(1750000,1875000,57,20),(1875000,2000000,57,20)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (1625000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile8 : certCheckBox20 (1625000) (1750000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile9 : certCheckBox20 (1750000) (1875000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile10 : certCheckBox20 (1875000) (2000000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7,tile8,tile9,tile10] <;> decide +kernel
end Zero19Row8
end

section
namespace Zero19Row1
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(939693,342020),(-173648,-984808),(766044,642788),(766044,-642788),(173648,-984808),(-500000,866025),(500000,866025),(-939693,342020),(939693,-342020),(-500000,-866025),(500000,-866025),(-173648,984808),(-766044,642788),(-766044,-642788),(173648,984808),(-939693,-342020),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,2),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,4),(1500000,2000000,19,8)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row1

namespace Zero19Row2
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(766044,642788),(-939693,342020),(173648,984808),(173648,-984808),(-939693,-342020),(-500000,-866025),(-500000,866025),(766044,-642788),(766044,-642788),(-500000,866025),(-500000,-866025),(-939693,-342020),(173648,-984808),(173648,984808),(-939693,342020),(766044,642788),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,4),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,4),(1000000,1500000,19,2),(1500000,2000000,19,2)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row2

namespace Zero19Row3
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(500000,866025),(500000,866025),(-500000,866025),(-500000,-866025),(-500000,866025),(1000000,0),(-1000000,0),(-500000,866025),(500000,-866025),(1000000,0),(-1000000,0),(500000,-866025),(500000,866025),(500000,-866025),(-500000,-866025),(-500000,-866025),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1500000,-1000000,19,16),(-1000000,-500000,19,4),(-500000,0,19,4),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,2)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1500000) (-1000000) 19 19 16 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1500000) 1500000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5] <;> decide +kernel
end Zero19Row3

namespace Zero19Row4
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(173648,984808),(766044,-642788),(-939693,342020),(-939693,-342020),(766044,642788),(-500000,866025),(-500000,-866025),(173648,-984808),(173648,-984808),(-500000,-866025),(-500000,866025),(766044,642788),(-939693,-342020),(-939693,342020),(766044,-642788),(173648,984808),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,4),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,4),(1000000,1500000,19,2),(1500000,2000000,19,2)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row4

namespace Zero19Row6
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-500000,866025),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(1000000,0),(1000000,0),(-500000,-866025),(-500000,-866025),(1000000,0),(1000000,0),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,866025),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,10),(-500000,0,19,10),(0,500000,19,10),(500000,1000000,19,5)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row6

namespace Zero19Row7
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-766044,642788),(939693,342020),(173648,-984808),(173648,984808),(-939693,342020),(-500000,866025),(500000,866025),(766044,642788),(-766044,-642788),(-500000,-866025),(500000,-866025),(939693,-342020),(-173648,-984808),(-173648,984808),(-939693,-342020),(766044,-642788),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,8),(-500000,0,19,4),(0,500000,19,4),(500000,1000000,19,4)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row7

namespace Zero19Row9
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-1000000,0),(-1000000,0),(1000000,0),(1000000,0),(1000000,0),(1000000,0),(-1000000,0),(1000000,0),(-1000000,0),(1000000,0),(-1000000,0),(-1000000,0),(-1000000,0),(-1000000,0),(1000000,0),(1000000,0),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,8),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,8)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row9

namespace Zero19Row10
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-939693,-342020),(173648,984808),(766044,642788),(766044,-642788),(173648,-984808),(-500000,866025),(-500000,-866025),(-939693,342020),(-939693,342020),(-500000,-866025),(-500000,866025),(173648,-984808),(766044,-642788),(766044,642788),(173648,984808),(-939693,-342020),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1875000,57,20),(-1875000,-1750000,57,20),(-1750000,-1625000,57,20),(-1625000,-1500000,57,20),(-1500000,-1000000,19,8),(-1000000,-500000,19,8),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,8),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1875000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1875000) (-1750000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1750000) (-1625000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-1625000) (-1500000) 19 57 20 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (-1500000) (-1000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile8 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile9 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile10 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7,tile8,tile9,tile10] <;> decide +kernel
end Zero19Row10

namespace Zero19Row11
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-766044,-642788),(939693,-342020),(173648,984808),(173648,-984808),(-939693,-342020),(-500000,-866025),(500000,-866025),(766044,-642788),(-766044,642788),(-500000,866025),(500000,866025),(939693,342020),(-173648,984808),(-173648,-984808),(-939693,342020),(766044,642788),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,4),(-500000,0,19,4),(0,500000,19,4),(500000,1000000,19,8)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row11

namespace Zero19Row12
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-500000,-866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,866025),(1000000,0),(1000000,0),(-500000,866025),(-500000,866025),(1000000,0),(1000000,0),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,-866025),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,5),(-500000,0,19,10),(0,500000,19,10),(500000,1000000,19,10)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 10 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row12

namespace Zero19Row14
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(173648,-984808),(766044,642788),(-939693,-342020),(-939693,342020),(766044,-642788),(-500000,-866025),(-500000,866025),(173648,984808),(173648,984808),(-500000,866025),(-500000,-866025),(766044,-642788),(-939693,342020),(-939693,-342020),(766044,642788),(173648,-984808),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,2),(-1500000,-1000000,19,2),(-1000000,-500000,19,4),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,4),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row14

namespace Zero19Row15
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(500000,-866025),(500000,-866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(1000000,0),(-1000000,0),(-500000,-866025),(500000,866025),(1000000,0),(-1000000,0),(500000,866025),(500000,-866025),(500000,866025),(-500000,866025),(-500000,866025),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1500000,-1000000,19,2),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,4),(500000,1000000,19,4),(1000000,1500000,19,16)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (1000000) (1500000) 19 19 16 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-1500000) 1500000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5] <;> decide +kernel
end Zero19Row15

namespace Zero19Row16
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(766044,-642788),(-939693,-342020),(173648,-984808),(173648,984808),(-939693,342020),(-500000,866025),(-500000,-866025),(766044,642788),(766044,642788),(-500000,-866025),(-500000,866025),(-939693,342020),(173648,984808),(173648,-984808),(-939693,-342020),(766044,-642788),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,2),(-1500000,-1000000,19,2),(-1000000,-500000,19,4),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,4),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row16

namespace Zero19Row17
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(939693,-342020),(-173648,984808),(766044,-642788),(766044,642788),(173648,984808),(-500000,-866025),(500000,-866025),(-939693,-342020),(939693,342020),(-500000,866025),(500000,866025),(-173648,-984808),(-766044,-642788),(-766044,642788),(173648,-984808),(-939693,342020),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,8),(-1500000,-1000000,19,4),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,2),(1500000,2000000,19,4)]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 8 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row17
end

section
namespace Zeros19
open Complex LowHeightCert20 LowHeightCert16
noncomputable def height (k : Fin 18) : ℝ := ![0,2,2,3/2,2,0,1,1,2,1,2,1,1,0,2,3/2,2,2] k

theorem safe_values {m : ℕ} [NeZero m] (hm : m = 19) (χ : DirichletCharacter ℂ m)
    (ne : χ ≠ 1) (k : Fin 18) (e : χ (2 : ZMod m) = RootsNineteen.v k)
    (pos : 0 < height k) (t : ℝ) (ht : |t| ≤ height k) :
    DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  subst m
  fin_cases k
  · norm_num [height] at pos
  · have row : RootsNineteen.table 1 = Zero19Row1.tab := by decide
    have bound := RootsNineteen.binds (k := 1) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row1.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 2 = Zero19Row2.tab := by decide
    have bound := RootsNineteen.binds (k := 2) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row2.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 3 = Zero19Row3.tab := by decide
    have bound := RootsNineteen.binds (k := 3) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1500000) 1500000 Zero19Row3.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 4 = Zero19Row4.tab := by decide
    have bound := RootsNineteen.binds (k := 4) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row4.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · norm_num [height] at pos
  · have row : RootsNineteen.table 6 = Zero19Row6.tab := by decide
    have bound := RootsNineteen.binds (k := 6) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row6.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 7 = Zero19Row7.tab := by decide
    have bound := RootsNineteen.binds (k := 7) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row7.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 8 = Zero19Row8.tab := by decide
    have bound := RootsNineteen.binds (k := 8) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row8.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 9 = Zero19Row9.tab := by decide
    have bound := RootsNineteen.binds (k := 9) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row9.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 10 = Zero19Row10.tab := by decide
    have bound := RootsNineteen.binds (k := 10) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row10.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 11 = Zero19Row11.tab := by decide
    have bound := RootsNineteen.binds (k := 11) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row11.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 12 = Zero19Row12.tab := by decide
    have bound := RootsNineteen.binds (k := 12) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row12.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · norm_num [height] at pos
  · have row : RootsNineteen.table 14 = Zero19Row14.tab := by decide
    have bound := RootsNineteen.binds (k := 14) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row14.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 15 = Zero19Row15.tab := by decide
    have bound := RootsNineteen.binds (k := 15) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1500000) 1500000 Zero19Row15.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 16 = Zero19Row16.tab := by decide
    have bound := RootsNineteen.binds (k := 16) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row16.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 17 = Zero19Row17.tab := by decide
    have bound := RootsNineteen.binds (k := 17) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row17.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]

end Zeros19
end

section
noncomputable section
namespace MassNineteen
open Real Complex Finset RootsNineteen Zeros19 Conjectures.Goldbach.GmUnsmoothPsiApAux
open ModSixteenLowFinal
def fee (k : Fin 18) : ℝ := ![0,0,0,51/10,0,16,36/5,36/5,0,36/5,0,36/5,36/5,16,0,51/10,0,0] k
theorem fee_nn (k : Fin 18) : 0≤fee k := by fin_cases k <;> norm_num [fee]
theorem total : ∑ χ∈(univ:Finset Ch).erase 1,fee (label χ) ≤ 79 := by
  classical
  calc _ = ∑ k∈((univ:Finset Ch).erase 1).image label,fee k := (sum_image (fun _ _ _ _ e=>inj e)).symm
       _ ≤ ∑ k : Fin 18,fee k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>fee_nn k)
       _ ≤ 79 := by norm_num [Fin.sum_univ_succ,fee]
theorem cond {χ : Ch} (ne : χ≠1) : χ.conductor=19 := ((Nat.dvd_prime (by decide : Nat.Prime 19)).mp χ.conductor_dvd_level).resolve_left (fun e=>ne (χ.eq_one_iff_conductor_eq_one.mpr e))
theorem count19 : nUpper 19 2 < 9 := by
  have pe : 38/(2*Real.pi*Real.exp 1) ≤ (2.3:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h:=mul_le_mul Real.pi_gt_d4.le Real.exp_one_gt_d9.le (by norm_num) (by positivity)
    linarith
  have lp := (Real.log_le_sub_one_of_pos (by positivity : 0<38/(2*Real.pi*Real.exp 1))).trans (sub_le_sub_right pe 1)
  have pp : 2/Real.pi ≤ (0.64:ℝ) := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  have prod := (mul_le_mul_of_nonneg_left lp (by positivity : 0≤2/Real.pi)).trans (mul_le_mul_of_nonneg_right pp (by norm_num))
  have log38 := (logLo_le_log_le_logHi (n:=38) (by decide)).2
  norm_num [logHi] at log38
  unfold nUpper
  norm_num only [Nat.cast_ofNat,show (19:ℝ)*2=38 by norm_num]
  linarith
theorem hlow (grh : GRHHyp) (χ : Ch) (ne : χ≠1) (Z : Finset ℂ) (_ : NeZero χ.conductor)
    (hz : ∀ z:ℂ,z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤2 ∧ χ.primitiveCharacter.LFunction z=0) :
    ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖ ≤ fee (label χ) := by
  have pr:=χ.primitiveCharacter_isPrimitive
  have nc : χ.primitiveCharacter≠1 := prim_ne_one (χ:=χ) (by rw [cond ne];decide)
  have e : χ.primitiveCharacter (2:ZMod χ.conductor)=v (label χ) := by
    have ha:=χ.primitiveCharacter_apply_of_isCoprime (a:=(2:ℤ)) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    simpa using ha.trans (mark χ)
  have nz : label χ≠0 := RootsNineteen.label_nonzero ne
  have re (z) (h : z∈Z) : z.re=1/2 := by
    obtain ⟨l,u,_,v⟩:=(hz z).mp h
    exact GoldbachR581.Triangular.re_eq_half_of_grh grh pr l u v
  have avoid (z) (h : z∈Z) (pos : 0<height (label χ)) : height (label χ) < |z.im| := by
    by_contra! ht
    have hi := Zeros19.safe_values (cond ne) _ nc _ e pos _ ht
    have zz : z=(1/2:ℂ)+(z.im:ℂ)*I := Complex.ext (by simp [re z h]) (by simp)
    exact hi (zz ▸ ((hz z).mp h).2.2.2)
  have nle := zeroCount_le_nUpper _ pr Z hz (v:=2) le_rfl le_rfl
  rw [Finset.filter_true_of_mem (fun z h=>((hz z).mp h).2.2.1)] at nle
  rw [show nUpper χ.conductor 2=nUpper 19 2 by rw [cond ne]] at nle
  have mass : (∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)) ≤ 8 := by
    rw [←Nat.cast_sum] at nle ⊢
    have h : (∑ z∈Z,analyticOrderNatAt χ.primitiveCharacter.LFunction z)<9 := by exact_mod_cast nle.trans_lt count19
    exact_mod_cast (by omega : (∑ z∈Z,analyticOrderNatAt χ.primitiveCharacter.LFunction z)≤8)
  have bound (b : ℝ) (hb : 0≤b) (point : ∀ z∈Z,1≤b*‖z‖) :
      ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖ ≤ 8*b := by
    calc _ ≤ ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)*b := by
            apply sum_le_sum
            intro z h
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            rw [inv_eq_one_div,div_le_iff₀ (by linarith [half_le_norm_of_re_eq_half (re z h)] : 0<‖z‖)]
            exact point z h
         _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right mass hb
  have general := bound 2 (by norm_num) (fun z h=>by linarith [half_le_norm_of_re_eq_half (re z h)])
  by_cases strong : height (label χ)=2
  · have empty : Z=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z h=>by
      have x:=avoid z h (by rw [strong];norm_num);rw [strong] at x;exact (not_lt.mpr ((hz z).mp h).2.2.1) x)
    rw [empty,sum_empty];exact fee_nn _
  have bounded_height (b h r : ℝ) (posr : 0≤r) (hb : 1≤b*r) (br : r^2≤1/4+h^2)
      (hpos : 0<h) (eq : height (label χ)=h) : (∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖)≤8*b := by
    have b0 : 0≤b := by by_contra! x; nlinarith only [mul_nonpos_of_nonpos_of_nonneg x.le posr,hb]
    apply bound b b0
    intro z hz
    have tall:=avoid z hz (by rwa [eq])
    rw [eq] at tall
    have sqim := pow_le_pow_left₀ hpos.le tall.le 2
    rw [sq_abs] at sqim
    have ns : r^2≤‖z‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,re z hz]
      nlinarith only [br,sqim]
    have nr := (sq_le_sq₀ posr (norm_nonneg z)).mp ns
    exact hb.trans (mul_le_mul_of_nonneg_left nr b0)
  by_cases w : height (label χ)=3/2
  · have t:=bounded_height (51/80) (3/2) 1.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) w
    have f (k : Fin 18) (hk : height k=3/2) : fee k=51/10 := by
      fin_cases k <;> norm_num [height,fee] at *
    rw [f _ w];linarith only [t]
  by_cases one : height (label χ)=1
  · have t:=bounded_height (9/10) 1 1.115 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one
    have f (k : Fin 18) (hk : height k=1) : fee k=36/5 := by
      fin_cases k <;> norm_num [height,fee] at *
    rw [f _ one];linarith only [t]
  have f (k : Fin 18) (nn : k≠0) (a : height k≠2) (b : height k≠3/2) (c : height k≠1) : fee k=16 := by
    fin_cases k <;> norm_num [height,fee] at *
  rw [f _ nz strong w one]
  linarith only [general]

end MassNineteen
end
end

section
/- Adapted from ModSixteenRoute and ModSixteenAnalyticTail in published Task1bf54398, Apache-2.0. -/
noncomputable section
namespace SharpNineteen
open Classical Real Complex Finset Conjectures.Goldbach.GmUnsmoothPsiApAux
open ModSixteenSharpTail ModSixteenZetaIBP ModSixteenRoute ModSixteenLowFinal ModSixteenAnalyticTail
theorem psi19 (hGRH:GRHHyp) {d a c:ℕ} [NeZero d] (hd3:3≤d) (hd19:d≤19) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) {x:ℝ} (hx:300000000000≤x) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) : let ph:ℝ:=(d.totient:ℝ)
  |psiAP x d a-x/ph|/√x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x) + zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/ph:=by
 intro ph;have hx0:0<x:=by linarith only[hx]
 have hsx_ge:(547722:ℝ)≤√x:=Real.le_sqrt_of_sq_le (by linarith only[hx])
 have hsx_pos:0<√x:=by linarith only[hsx_ge]
 have hc2R:(2:ℝ)≤(c:ℝ):=by exact_mod_cast hc2
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hc0:(0:ℝ)<(c:ℝ):=by linarith only[hc2R]
 set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_lo:2/√x≤δ:=div_le_div_of_nonneg_right hc2R hsx_pos.le;have hδ_hi:δ≤32/√x:=div_le_div_of_nonneg_right hc32R hsx_pos.le;have hδ_small:δ≤1/10000:=by
  have:32/√x≤32/547722:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsx_ge
  linarith only[hδ_hi,this]
 have hU_ge:20000≤U:=by dsimp [U];rw[le_div_iff₀ hδ0];linarith only[hδ_small]
 have hph_ge2:(2:ℝ)≤ph:=by dsimp [ph];exact_mod_cast totient_ge_two_of_three_le hd3
 have hph_pos:0<ph:=by linarith only[hph_ge2]
 have hd_lt_sx:(d:ℝ)<√x:=by
  have:(d:ℝ)≤19:=by exact_mod_cast hd19
  linarith only[this,hsx_ge]
 have hω:(d.primeFactors.card:ℝ)≤2:=by exact_mod_cast hpf
 have hlog_expy:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → Real.log (rexp δ*y)≤Real.log x+2*δ:=by
  intro y _ hy_hi;have h1:rexp δ*y≤x*rexp (2*δ):=by
   calc rexp δ*y≤rexp δ*(x*rexp δ):=mul_le_mul_of_nonneg_left hy_hi (Real.exp_pos _).le
    _=x*(rexp δ*rexp δ):=by ring
    _=x*rexp (2*δ):=by rw[← Real.exp_add];ring_nf
  have hy0:0<y:=lt_of_lt_of_le (by positivity) ‹x*rexp (-δ)≤y›
  calc Real.log (rexp δ*y)≤Real.log (x*rexp (2*δ)) := Real.log_le_log (by positivity) h1
   _=Real.log x+2*δ:=by rw[Real.log_mul hx0.ne' (Real.exp_pos _).ne',Real.log_exp]
 have hsqy_le:∀ y:ℝ,y≤x*rexp δ→√y≤√x*rexp (δ/2):=by
  intro y hy_hi
  calc √y≤√(x*rexp δ):=Real.sqrt_le_sqrt hy_hi
   _=√x*√(rexp δ):=Real.sqrt_mul hx0.le _
   _=√x*rexp (δ/2):=by rw[← Real.exp_half δ]
 have hnonprinc_bnd:∀ (y:ℝ),x*rexp (-δ)≤y→y≤x*rexp δ → ∀ (χ:DirichletCharacter ℂ d),χ≠1 → ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
  intro y hy_lo hy_hi χ hχ1;set q:=χ.conductor;have:NeZero q:=⟨χ.conductor_ne_zero⟩;have hq2:2≤q:=two_le_conductor_of_ne_one χ hχ1;have hq_le_d:q≤d:=Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hq_lt_sx:(q:ℝ)<√x:=lt_of_le_of_lt (by exact_mod_cast hq_le_d) hd_lt_sx
  set χq:=χ.primitiveCharacter;have hχq:χq.IsPrimitive:=χ.primitiveCharacter_isPrimitive;have hagree:∀ n:ℕ,Nat.Coprime n d→χ (n:ZMod d)=χq (n:ZMod q):=fun n hn=>by
   dsimp [χq];simpa using (χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime).symm
  have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have heuler:=smoothed_euler_loss χ χq hagree hy2 hδ0;set T₀:ℝ:=TH χ;have hT2:2≤T₀:=hT2 χ;have hT8:T₀≤8:=hT8 χ;obtain ⟨Zlow,hZlow_mem,hprim_bnd⟩:=primitiveCharacter_smooth_split_bound hGRH hq2 χq hχq (by linarith only[hx]:(340000:ℝ)≤x) hq_lt_sx hδ_lo hδ_hi hy_lo hy_hi hT2 (by linarith only[hT8,hU_ge]:T₀≤2/δ) (fun Z _=>Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)
  have hterm:∀ z∈Zlow,‖((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖):=by
   intro z hz;have hy0:0<y:=by linarith only[hy2]
   obtain ⟨hre0,hre1,-,hzero⟩:=(hZlow_mem z).mp hz;have hre:z.re=1/2:=zero_re_eq_half hGRH χq hχq hre0 hre1 hzero;have hyz:‖(y:ℂ)^z‖=√y:=by
    rw[Complex.norm_cpow_eq_rpow_re_of_pos hy0,hre,Real.sqrt_eq_rpow]
   have hk:=(mellinKernel_bound_half hδ0 (by linarith only[hδ_small]) hre).1
   rw[norm_div,norm_mul,norm_mul,hyz,Complex.norm_natCast]
   calc (analyticOrderNatAt χq.LFunction z:ℝ)*√y*‖mellinKernel δ z‖/‖z‖ ≤ (analyticOrderNatAt χq.LFunction z:ℝ)*√y*(1+δ^2/32)/‖z‖:=by
         gcongr
    _=_:=by ring
  have hlowb:‖∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z * mellinKernel δ z/z‖≤√y*(1+δ^2/32)*PN χ := calc _≤∑ z∈Zlow,√y*(1+δ^2/32) * ((analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖) := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _=√y*(1+δ^2/32) * ∑ z∈Zlow,(analyticOrderNatAt χq.LFunction z:ℝ)/‖z‖:=by rw[Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (hlow χ hχ1 Zlow inferInstance hZlow_mem) (by positivity)
  have hztail_le:U^2*nUpper q (x^2)/(x^2)^3≤0.002:=by
   have hqm1:1≤qmaxNat d:=by unfold qmaxNat;split_ifs<;>omega
   have hqm_d:qmaxNat d≤d:=by unfold qmaxNat;split_ifs<;>omega
   have hq_qm:q≤qmaxNat d:=conductor_le_qmaxNat hd3 χ;have hmono:nUpper q (x^2)≤nUpper (qmaxNat d) (x^2):=by
    unfold nUpper;have hqpos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
    have hqdR:(q:ℝ)≤(qmaxNat d:ℝ):=by exact_mod_cast hq_qm
    have h1:Real.log ((q:ℝ)*x^2/(2*π*rexp 1)) ≤ Real.log ((qmaxNat d:ℝ)*x^2/(2*π*rexp 1)) := Real.log_le_log (by positivity) (by gcongr)
    have h2:Real.log ((q:ℝ)*x^2)≤Real.log ((qmaxNat d:ℝ)*x^2) := Real.log_le_log (by positivity) (by gcongr)
    nlinarith[div_nonneg (sq_nonneg x) Real.pi_pos.le]
   have h2:=primitiveCharacter_zero_tail hqm1 hqm_d (by linarith only[hx]:(340000:ℝ)≤x) hd_lt_sx hδ0 hδ_lo
   have h3:U^2*nUpper q (x^2)/(x^2)^3≤U^2*nUpper (qmaxNat d) (x^2)/(x^2)^3:=by gcongr
   dsimp only[U] at h3 ⊢;linarith only[h3,h2]
  have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hsum_nn:0≤(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
   have hp2_nn:=zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge;have hp3_nn:=zeroSumPart3_nonneg_gen hq2 hU_ge;positivity
  have htri:‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ‖(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) - (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q))‖ + ‖∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)‖:=by
   set A:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d);set B:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)
   calc ‖A‖=‖(A-B)+B‖:=by ring_nf
    _≤‖A-B‖+‖B‖:=norm_add_le _ _
  have hsqrt_part:√y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3)) ≤ √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))):=by
   have hmid:(1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/32)*zeroTailPart2 q T₀ U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002):=by
    have hb:(1+δ^2/8)*(zeroSumPart3 q U+U^2*nUpper q (x^2)/(x^2)^3) ≤ (1+δ^2/8)*(zeroSumPart3 q U+0.002) := mul_le_mul_of_nonneg_left (by linarith only[hztail_le]) (by positivity)
    linarith only[hb]
   calc √y*_ ≤ √y*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_left hmid (Real.sqrt_nonneg _)
    _≤(√x*rexp (δ/2))*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn
    _=_:=by ring
  have hchi_eq:√x*chiTermP x c q T₀ (PN χ) = √x*(rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T₀ U 0 + (1+δ^2/8)*(zeroSumPart3 q U+0.002))) + ((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ)) + √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   unfold chiTermP chiTerm;dsimp only[δ,U];field_simp[hsx_pos.ne']
  have hpen:√y*(1+δ^2/32)*PN χ ≤ √x*rexp (δ/2)*(1+δ^2/32)*PN χ:=by
   have:=hsqy_le y hy_hi;have:=hPN χ;gcongr
  have hsplit:=norm_sub_le ((∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χq (n:ZMod q)) + ∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z) (∑ z∈Zlow,((analyticOrderNatAt χq.LFunction z:ℕ):ℂ)*(y:ℂ)^z*mellinKernel δ z/z);rw[add_sub_cancel_right] at hsplit;rw[hchi_eq];linarith only[htri,heuler,heuler2,hprim_bnd,hsqrt_part,hlowb,hpen,hsplit]
 set S_np:ℝ:=∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ);have horth_diff:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → let S_ap:ℝ:=∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)) else 0
   let S_pr:ℝ:=(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)).re
   |ph*S_ap-S_pr|≤√x*S_np:=by
  intro y hy_lo hy_hi S_ap S_pr;have horth:=smooth_orthogonality ha y δ;have hre_lhs:((d.totient:ℂ) * (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)).re=ph*S_ap:=by
   have hcast:(∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, if Nat.ModEq d n a then
      ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)
     else 0)=((S_ap:ℝ):ℂ):=by
    dsimp [S_ap];rw[Complex.ofReal_sum];refine Finset.sum_congr rfl fun n _=>by split_ifs<;>simp
   rw[hcast,show (d.totient:ℂ)=((ph:ℝ):ℂ) from (Complex.ofReal_natCast d.totient).symm, ← Complex.ofReal_mul,Complex.ofReal_re]
  have hsplit:(∑ χ:DirichletCharacter ℂ d,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)) = (∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ) * (1:DirichletCharacter ℂ d) (n:ZMod d)) + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d):=by
   rw[← Finset.add_sum_erase _ _ (Finset.mem_univ (1:DirichletCharacter ℂ d))];congr 1;have hunit:IsUnit (a:ZMod d)⁻¹:=by
    obtain ⟨u,hu⟩:=(ZMod.isUnit_iff_coprime a d).mpr ha;rw[← hu,ZMod.inv_coe_unit];exact (u⁻¹).isUnit
   rw[MulChar.one_apply hunit,one_mul]
  have hsub_eq:ph*S_ap-S_pr = (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1,χ (a:ZMod d)⁻¹ * ∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)).re:=by
   have hre:=congrArg Complex.re horth;rw[hre_lhs,hsplit,Complex.add_re] at hre;dsimp [S_pr];linarith only[hre]
  rw[hsub_eq];refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, ‖χ (a:ZMod d)⁻¹*∑ n∈Finset.Icc 1 ⌊rexp δ*y⌋₊, ((ArithmeticFunction.vonMangoldt n*smoothPhi δ (Real.log ((n:ℝ)/y)):ℝ):ℂ)*χ (n:ZMod d)‖ ≤ ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, √x*chiTermP x c χ.conductor (TH χ) (PN χ):=by
        refine Finset.sum_le_sum fun χ hχ=>?_
        rw[norm_mul];have h1:‖χ (a:ZMod d)⁻¹‖≤1:=χ.norm_le_one _;have h2:=hnonprinc_bnd y hy_lo hy_hi χ (Finset.ne_of_mem_erase hχ)
        calc ‖χ (a:ZMod d)⁻¹‖*_≤1*_:=mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _=_:=one_mul _
      _≤√x*chiTermP x c χ.conductor (TH χ) (PN χ):=h2
   _=√x*S_np:=by rw[← Finset.mul_sum]
 have hpr_err_le:∀ y:ℝ,x*rexp (-δ)≤y→y≤x*rexp δ → √y*((1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+(d.primeFactors.card:ℝ)*Real.log (rexp δ*y) ≤ √x*zetaTerm x c:=by
  intro y hy_lo hy_hi;have hy2:2≤y:=by
   have h1:1-δ≤rexp (-δ):=by linarith only[Real.add_one_le_exp (-δ)]
   nlinarith only[h1,hδ_small,hy_lo,hx]
  have hsum_nn:0≤(1+δ^2/32)*zetaTailPart2 14 U+(1+δ^2/8)*(zetaSumPart3 U+0.002):=by
   have hp2_nn:=zetaTailPart2_nonneg hU_ge;have hp3_nn:=zetaSumPart3_nonneg hU_ge;positivity
  have hsq_bnd:√y*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) ≤ √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) := mul_le_mul_of_nonneg_right (hsqy_le y hy_hi) hsum_nn;have heuler2:(d.primeFactors.card:ℝ)*Real.log (rexp δ*y)≤2*(Real.log x+2*δ) := mul_le_mul hω (hlog_expy y hy_lo hy_hi) (Real.log_nonneg (by nlinarith only[hy2,Real.one_le_exp hδ0.le])) (by norm_num)
  have hzeta_eq:√x*zetaTerm x c = √x*rexp (δ/2)*((1+δ^2/32)*zetaTailPart2 14 U + (1+δ^2/8)*(zetaSumPart3 U+0.002)) + 8*rexp δ/δ+1+2*(Real.log x+2*δ):=by
   unfold zetaTerm;dsimp only[δ,U];field_simp[hc0.ne',hsx_pos.ne'];ring
  rw[hzeta_eq];linarith only[hsq_bnd,heuler2]
 obtain ⟨hsand_lo,hsand_hi⟩:=smoothPhi_ap_sandwich (by linarith only[hx]:(2:ℝ)≤x) hδ0 d a
 have hy_lo_le_hi:x*rexp (-δ)≤x*rexp δ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only[hδ0])) hx0.le
 have hpr_lo:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi le_rfl hy_lo_le_hi).1
 have hpr_hi:=(smooth_principal_sharp_bounds hGRH hd3 (by linarith only[hx]) hδ_lo hδ_hi hy_lo_le_hi le_rfl).2
 have hpr_err_lo:=hpr_err_le (x*rexp (-δ)) le_rfl hy_lo_le_hi;have hpr_err_hi:=hpr_err_le (x*rexp δ) hy_lo_le_hi le_rfl;have horth_lo:=horth_diff (x*rexp (-δ)) le_rfl hy_lo_le_hi;have horth_hi:=horth_diff (x*rexp δ) hy_lo_le_hi le_rfl;have hsinh_ge1:1≤((rexp (δ/2)-rexp (-(δ/2)))/δ)^2:=by
  have h:=sinh_div_sq_ge_one (show 0<δ/2 by linarith only[hδ0])
  simpa[show 2*(δ/2)=δ by ring] using h
 have hsinh_le:((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ^2/8:=by
  have h:=sinh_div_sq_le (show 0<δ/2 by linarith only[hδ0]) (by linarith only[hδ_small])
  simpa[show 2*(δ/2)=δ by ring,show (δ/2)^2/2=δ^2/8 by ring] using h
 have hexp_ub:rexp δ≤1+δ+δ^2:=by
  linarith only[exp_sub_one_le_of_nonneg_le_half hδ0.le (by linarith only[hδ_small]:δ≤1/2)]
 have hshift_hi:(x*rexp δ)*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2-x ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have hprod:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤1+δ+2*δ^2:=by
   have h1:rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2≤(1+δ+δ^2)*(1+δ^2/8) := mul_le_mul hexp_ub hsinh_le (by positivity) (by positivity)
   have hδ3:δ^3≤δ^2:=by nlinarith only[hδ0,hδ_small]
   have hδ4:δ^4≤δ^2:=by nlinarith only[hδ0,hδ_small,hδ3]
   nlinarith only[h1,hδ0,hδ_small,hδ3,hδ4]
  have hdx:(δ+2*δ^2)*x=((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hxm:x*(rexp δ*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2)≤x*(1+δ+2*δ^2) := mul_le_mul_of_nonneg_left hprod hx0.le;rw[mul_assoc];linarith only[hxm,hdx]
 have hshift_lo:x-(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 ≤ ((c:ℝ)+2*(c:ℝ)^2/√x)*√x:=by
  have h1:x*rexp (-δ)≤(x*rexp (-δ))*((rexp (δ/2)-rexp (-(δ/2)))/δ)^2 := le_mul_of_one_le_right (by positivity) hsinh_ge1
  have h2:x-x*rexp (-δ)≤δ*x:=by
   have h3:=one_sub_exp_neg_le_of_nonneg (u:=δ);nlinarith only[h3,hx0]
  have hdx:δ*x=(c:ℝ)*√x:=by
   dsimp [δ];have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hsx_pos.ne'];nlinarith only[hsq]
  have hpos2:0≤(2*(c:ℝ)^2/√x)*√x:=by positivity
  linarith only[h1,h2,hdx,hpos2]
 have habs_ph:|ph*psiAP x d a-x| ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
  have hhi_psi:ph*psiAP x d a-x ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*psiAP x d a≤ph*_:=mul_le_mul_of_nonneg_left hsand_hi hph_pos.le;have h2:=(abs_le.mp horth_hi).2;have heu_nn:0≤(d.primeFactors.card:ℝ)*Real.log (rexp δ*(x*rexp δ)):=by
    have he1:1≤rexp δ:=Real.one_le_exp hδ0.le;have hxe:1≤x*rexp δ:=by nlinarith only[hx,he1]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith only[hxe,he1]))
   dsimp only[U] at hpr_err_hi;linarith only[h1,h2,hpr_hi,hpr_err_hi,hshift_hi,heu_nn]
  have hlo_psi:x-ph*psiAP x d a ≤ (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x:=by
   have h1:ph*_≤ph*psiAP x d a:=mul_le_mul_of_nonneg_left hsand_lo hph_pos.le;have h2:=(abs_le.mp horth_lo).1;dsimp only[U] at hpr_err_lo;linarith only[h1,h2,hpr_lo,hpr_err_lo,hshift_lo]
  rw[abs_le];constructor<;>linarith only[hhi_psi,hlo_psi]
 have hdiv:|psiAP x d a-x/ph|/√x=|ph*psiAP x d a-x|/(ph*√x):=by
  have heq:psiAP x d a-x/ph=(ph*psiAP x d a-x)/ph:=by field_simp[hph_pos.ne']
  rw[heq,abs_div,abs_of_pos hph_pos,div_div]
 rw[hdiv];have hrhs_eq : ((((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)*√x)/(ph*√x) = (((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c+S_np)/ph:=by
  field_simp[hph_pos.ne',hsx_pos.ne']
 rw[← hrhs_eq];exact div_le_div_of_nonneg_right habs_ph (by positivity)
noncomputable def chiTermBox19 (A B c q pT:ℕ):ℝ := let sA_lo:ℝ:=(Nat.sqrt A:ℝ)
 let logA_lo:ℝ:=(logLo A:ℝ)/1000000;let logB_hi:ℝ:=(logHi B:ℝ)/1000000;let logQ_hi:ℝ:=(logHi q:ℝ)/1000000;let logc_lo:ℝ:=(logLo c:ℝ)/1000000;let logc_hi:ℝ:=(logHi c:ℝ)/1000000;let logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;let logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;let T0:ℝ:=(pT:ℝ)/10;let d_hi:ℝ:=(c:ℝ)/sA_lo;let exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;let logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;let logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;let U_lo:ℝ:=2*sA_lo/(c:ℝ);let p2:ℝ:=(1/3.1415)*((0.1223:ℝ)*(logU_hi-logT_lo) + (logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;let p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) + ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo

lemma log19 {q:ℕ} (hq2:2≤q) (hq:q≤19) : (logHi q:ℝ)/1000000≤2.96 := by
  interval_cases q <;> norm_num [logHi]
lemma term19 {A B c q pT:ℕ} {x:ℝ} (hA:300000000000≤A) (hAx:(A:ℝ)≤x) (hxB:x≤(B:ℝ)) (hc2:2≤c) (hc32:c≤32) (hq2:2≤q) (hq10:q≤19) (hpT20:20≤pT) (hpT80:pT≤80) (hpT_lo:logHi 10≤logLo pT) : chiTerm x c q ((pT:ℝ)/10)≤chiTermBox19 A B c q pT:=by
 unfold chiTerm chiTermBox19;set sA_lo:ℝ:=(Nat.sqrt A:ℝ);set logA_lo:ℝ:=(logLo A:ℝ)/1000000;set logB_hi:ℝ:=(logHi B:ℝ)/1000000;set logQ_hi:ℝ:=(logHi q:ℝ)/1000000;set logc_lo:ℝ:=(logLo c:ℝ)/1000000;set logc_hi:ℝ:=(logHi c:ℝ)/1000000;set logT_lo:ℝ:=((logLo pT:ℝ)-(logHi 10:ℝ))/1000000;set logT_hi:ℝ:=((logHi pT:ℝ)-(logLo 10:ℝ))/1000000;set T0:ℝ:=(pT:ℝ)/10;set δ:ℝ:=(c:ℝ)/√x;set U:ℝ:=2/δ;set d_hi:ℝ:=(c:ℝ)/sA_lo;set exp_dh:ℝ:=1+d_hi/2+(d_hi/2)^2;set logU_hi:ℝ:=0.693148+logB_hi/2-logc_lo;set logU_lo:ℝ:=0.693147+logA_lo/2-logc_hi;set U_lo:ℝ:=2*sA_lo/(c:ℝ);have hApos:(0:ℝ)<(A:ℝ):=by exact_mod_cast (by omega:0<A)
 have hx3e11:(300000000000:ℝ)≤x:=(by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hAx
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ) ≤ sA_lo:=by
  dsimp [sA_lo];exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:0<sA_lo:=by linarith only[hsA_ge]
 have hsx_ge_sA:sA_lo≤√x:=(isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hAx);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hAB:A≤B:=by
  have:(A:ℝ)≤(B:ℝ):=hAx.trans hxB;exact_mod_cast this
 have hlogx_lo:logA_lo≤Real.log x := (logLo_le_log_le_logHi (by omega:1≤A)).1.trans (Real.log_le_log hApos hAx)
 have hlogx_hi:Real.log x≤logB_hi := (Real.log_le_log hx0 hxB).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 have hlogc_lo:logc_lo≤Real.log (c:ℝ):=(logLo_le_log_le_logHi (by omega:1≤c)).1
 have hlogc_hi:Real.log (c:ℝ)≤logc_hi:=(logLo_le_log_le_logHi (by omega:1≤c)).2
 have hlogQ_hi:Real.log (q:ℝ)≤logQ_hi:=(logLo_le_log_le_logHi (by omega:1≤q)).2
 have hlogQ_lt:logQ_hi≤2.96:=log19 hq2 hq10;have hq_pos:(0:ℝ)<(q:ℝ):=by exact_mod_cast (by omega:0<q)
 have hq_log_nn:0≤Real.log (q:ℝ):=Real.log_nonneg (by exact_mod_cast (by omega:1≤q))
 have hT2:(2:ℝ)≤T0:=by
  dsimp [T0];have:(20:ℝ)≤(pT:ℝ):=by exact_mod_cast hpT20
  linarith only[this]
 have hT8:T0≤8:=by
  dsimp [T0];have:(pT:ℝ)≤80:=by exact_mod_cast hpT80
  linarith only[this]
 have hT_pos:0<T0:=by linarith only[hT2]
 have hlogT_eq:Real.log T0=Real.log (pT:ℝ)-Real.log (10:ℝ):=by
  dsimp [T0];exact Real.log_div (by exact_mod_cast (by omega:pT≠0)) (by norm_num)
 have hlogT_lo:logT_lo≤Real.log T0:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).1
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).2
  rw[hlogT_eq];dsimp [logT_lo];norm_num at h2;linarith only[h1,h2]
 have hlogT_hi:Real.log T0≤logT_hi:=by
  have h1:=(logLo_le_log_le_logHi (by omega:1≤pT)).2
  have h2:=(logLo_le_log_le_logHi (by norm_num:1≤10)).1
  rw[hlogT_eq];dsimp [logT_hi];norm_num at h2;linarith only[h1,h2]
 have hlogT_lo_nn:0≤logT_lo:=by
  dsimp [logT_lo];have:(logHi 10:ℝ)≤(logLo pT:ℝ):=by exact_mod_cast hpT_lo
  linarith only[this]
 have hc0:(0:ℝ)<(c:ℝ):=by exact_mod_cast (by omega:0<c)
 have hc32R:(c:ℝ)≤32:=by exact_mod_cast hc32
 have hδ0:0<δ:=div_pos hc0 hsx_pos;have hδ_le:δ≤d_hi:=div_le_div_of_nonneg_left hc0.le hsA_pos hsx_ge_sA;have hδ_half:δ≤1/2:=by
  dsimp [δ];rw[div_le_iff₀ hsx_pos];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hexp_dh_le:rexp (δ/2)≤exp_dh:=by
  have h1:=exp_sub_one_le_of_nonneg_le_half (by linarith only[hδ0]:0≤δ/2) (by linarith only[hδ_half]:δ/2≤1/2)
  dsimp [exp_dh];nlinarith only[h1,hδ0,hδ_le]
 have hU_eq:U=2*√x/(c:ℝ):=by dsimp [U,δ];field_simp[hc0.ne',hsx_pos.ne']
 have hU_ge20k:(20000:ℝ)≤U:=by
  rw[hU_eq,le_div_iff₀ hc0];linarith only[hsA_ge,hsx_ge_sA,hc32R]
 have hU_lo_le:U_lo≤U:=by rw[hU_eq];dsimp [U_lo];gcongr
 have hU_lo_pos:0<U_lo:=by dsimp [U_lo];positivity
 have hlogU_eq:Real.log U=Real.log 2+Real.log x/2-Real.log (c:ℝ):=by
  rw[hU_eq,Real.log_div (by positivity) hc0.ne',Real.log_mul (by norm_num) hsx_pos.ne',Real.log_sqrt hx0.le]
 have hl2_lo:(0.693147:ℝ)≤Real.log 2:=by linarith only[Real.log_two_gt_d9]
 have hl2_hi:Real.log 2≤(0.693148:ℝ):=by linarith only[Real.log_two_lt_d9]
 have hlogU_le:Real.log U≤logU_hi:=by dsimp [logU_hi];linarith only[hlogU_eq,hl2_hi,hlogx_hi,hlogc_lo]
 have hlogU_ge:logU_lo≤Real.log U:=by dsimp [logU_lo];linarith only[hlogU_eq,hl2_lo,hlogx_lo,hlogc_hi]
 have hpi_lo:(3.1415:ℝ)≤π:=Real.pi_gt_d4.le;have hK_lo:(2.8377:ℝ)≤Real.log (2*π*rexp 1):=log_two_pi_e_bounds.1;have hK_hi:Real.log (2*π*rexp 1)≤3:=by linarith only[log_two_pi_e_bounds.2]
 have hlogQ_neg:Real.log ((q:ℝ)/(2*π*rexp 1))≤logQ_hi-2.8377:=by
  rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hlogQ_hi,hK_lo]
 have hU20:=log_ge_nine_of_ge_20000 hU_ge20k;have hlT_hi3:Real.log T0≤3:=log_le_three_of_le_14 hT_pos (by linarith only[hT8])
 set p2:ℝ:=(1/3.1415)*((0.1223:ℝ)*(logU_hi-logT_lo)+(logU_hi^2-logT_lo^2)/2) + (0.35*logQ_hi+6.5)/T0+0.35*(1+logT_hi)/T0;have hp2_bnd:zeroTailPart2 q T0 U 0≤p2:=by
  unfold zeroTailPart2;dsimp [p2];have hlogU_sub_nn:0≤Real.log U-Real.log T0:=by linarith only[hU20,hlT_hi3]
  have hprod_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) ≤ (0.1223:ℝ)*(logU_hi-logT_lo):=by
   have coeff : Real.log ((q:ℝ)/(2*π*rexp 1))≤0.1223 := by linarith only [hlogQ_neg,hlogQ_lt]
   have length : Real.log U-Real.log T0≤logU_hi-logT_lo := by linarith only [hlogU_le,hlogT_lo]
   exact (mul_le_mul_of_nonneg_right coeff hlogU_sub_nn).trans (mul_le_mul_of_nonneg_left length (by norm_num))
  have hsq_le:((Real.log U)^2-(Real.log T0)^2)/2≤(logU_hi^2-logT_lo^2)/2:=by
   have h1:(Real.log U)^2≤logU_hi^2:=by nlinarith only[hU20,hlogU_le]
   have h2:logT_lo^2≤(Real.log T0)^2:=by nlinarith only[hlogT_lo,hlogT_lo_nn]
   linarith only[h1,h2]
  have hbr_le:Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2 ≤ (0.1223:ℝ)*(logU_hi-logT_lo)+(logU_hi^2-logT_lo^2)/2:=by linarith only[hprod_le,hsq_le]
  have hbr_nn:0≤(0.1223:ℝ)*(logU_hi-logT_lo)+(logU_hi^2-logT_lo^2)/2:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   have hm:=mul_le_mul_of_nonneg_right hd hlogU_sub_nn;have hlT_lo0:(0.693:ℝ)≤Real.log T0:=by
    have:=Real.log_le_log (by norm_num) hT2;linarith only[this,Real.log_two_gt_d9]
   nlinarith only[hU20,hlT_lo0,hlT_hi3,hm,hbr_le]
  have hinv_pi:1/π≤1/(3.1415:ℝ):=one_div_le_one_div_of_le (by norm_num) hpi_lo
  have hfirst:(1/π)*(Real.log ((q:ℝ)/(2*π*rexp 1))*(Real.log U-Real.log T0) + ((Real.log U)^2-(Real.log T0)^2)/2) ≤ (1/3.1415)*((0.1223:ℝ)*(logU_hi-logT_lo)+(logU_hi^2-logT_lo^2)/2):=by
   calc (1/π)*_≤(1/π)*((0.1223:ℝ)*(logU_hi-logT_lo)+(logU_hi^2-logT_lo^2)/2) := mul_le_mul_of_nonneg_left hbr_le (by positivity)
    _≤(1/3.1415)*_:=mul_le_mul_of_nonneg_right hinv_pi hbr_nn
  have hdiv1:(0.35*Real.log (q:ℝ)+6.5)/T0≤(0.35*logQ_hi+6.5)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogQ_hi]) hT_pos.le
  have hdiv2:0.35*(1+Real.log T0)/T0≤0.35*(1+logT_hi)/T0 := div_le_div_of_nonneg_right (by linarith only[hlogT_hi]) hT_pos.le
  rw[zero_div,sub_zero];linarith only[hfirst,hdiv1,hdiv2]
 set p3:ℝ:=(3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5) + (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo;have hp3_bnd:zeroSumPart3 q U≤p3:=by
  unfold zeroSumPart3;dsimp [p3];have harg_le:Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2 ≤ logQ_hi-2.8377+logU_hi+0.5:=by linarith only[hlogQ_neg,hlogU_le]
  have harg_nn:0≤logQ_hi-2.8377+logU_hi+0.5:=by
   have hd:-3≤Real.log ((q:ℝ)/(2*π*rexp 1)):=by
    rw[Real.log_div hq_pos.ne' (by positivity)];linarith only[hq_log_nn,hK_hi]
   linarith only[hd,hU20,harg_le]
  have h1:(3/(2*π))*(Real.log ((q:ℝ)/(2*π*rexp 1))+Real.log U+1/2) ≤ (3/(2*3.1415))*(logQ_hi-2.8377+logU_hi+0.5):=by
   have hpi3:3/(2*π)≤3/(2*3.1415) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only[hpi_lo])
   calc (3/(2*π))*_≤(3/(2*π))*(logQ_hi-2.8377+logU_hi+0.5) := mul_le_mul_of_nonneg_left harg_le (by positivity)
    _≤_:=mul_le_mul_of_nonneg_right hpi3 harg_nn
  have h2:(0.35*Real.log (q:ℝ)+6.5+0.35*(Real.log U+1/3))/U ≤ (0.35*logQ_hi+6.5+0.35*(logU_hi+1/3))/U_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hU20,hlogU_le]) (by linarith only[hlogQ_hi,hlogU_le]) hU_lo_pos hU_lo_le
  linarith only[h1,h2]
 have hp2_nn:0≤p2:=(zeroTailPart2_nonneg_gen hq2 hT2 hT8 hU_ge20k).trans hp2_bnd;have hp3_nn:0≤p3+0.002:=by linarith only[zeroSumPart3_nonneg_gen hq2 hU_ge20k,hp3_bnd]
 have hmain:rexp (δ/2)*((1+δ^2/32)*zeroTailPart2 q T0 U 0+(1+δ^2/8)*(zeroSumPart3 q U+0.002)) ≤ exp_dh*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)):=by
  have hsq:δ^2≤d_hi^2:=pow_le_pow_left₀ hδ0.le hδ_le 2;have h1:(1+δ^2/32)*zeroTailPart2 q T0 U 0≤(1+d_hi^2/32)*p2 := (mul_le_mul_of_nonneg_left hp2_bnd (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp2_nn)
  have h2:(1+δ^2/8)*(zeroSumPart3 q U+0.002)≤(1+d_hi^2/8)*(p3+0.002) := (mul_le_mul_of_nonneg_left (by linarith only[hp3_bnd]) (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith only[hsq]) hp3_nn)
  calc rexp (δ/2)*_≤rexp (δ/2)*((1+d_hi^2/32)*p2+(1+d_hi^2/8)*(p3+0.002)) := mul_le_mul_of_nonneg_left (by linarith only[h1,h2]) (Real.exp_pos _).le
   _≤exp_dh*_:=mul_le_mul_of_nonneg_right hexp_dh_le (by positivity)
 have htail:((3/2:ℝ)*(2.62*Real.log (q:ℝ)+11.78)+0.012+7*(Real.log x+2*δ))/√x ≤ ((3/2:ℝ)*(2.62*logQ_hi+11.78)+0.012+7*(logB_hi+2*d_hi))/sA_lo := div_le_div₀ (by linarith only[hq_log_nn,hlogQ_hi,hlogx_pos,hlogx_hi,hδ0,hδ_le]) (by linarith only[hlogQ_hi,hlogx_hi,hδ_le]) hsA_pos hsx_ge_sA
 exact add_le_add hmain htail
theorem from_sum (hGRH:GRHHyp) {d a c A B φ:ℕ} [NeZero d] (hd3:3≤d) (hd19:d≤19) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) (hA:300000000000≤A) (hφ:d.totient=φ) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) {S_box:ℝ} (hsum_le:∀ x:ℝ,(A:ℝ)≤x→x≤(B:ℝ) → (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))≤S_box) (hnum:(((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box)/(φ:ℝ) ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))) : ∀ n:ℕ,A≤n→n≤B → |∑ m∈Finset.range (n+1) with m % d=a % d,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(φ:ℝ)|≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 intro n hxA hxB;subst hφ;rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hxA_R:(A:ℝ)≤x:=by dsimp [x];exact_mod_cast hxA
 have hxB_R:x≤(B:ℝ):=by dsimp [x];exact_mod_cast hxB
 have hx3e11:(300000000000:ℝ)≤x := (by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hxA_R
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ)≤(Nat.sqrt A:ℝ):=by exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:(0:ℝ)<(Nat.sqrt A:ℝ):=by linarith only[hsA_ge]
 have hsx_ge_sA:(Nat.sqrt A:ℝ)≤√x := (isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hxA_R);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hlogx_hi:Real.log x≤(logHi B:ℝ)/1000000 := (Real.log_le_log hx0 hxB_R).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 suffices hdiv:|psiAP x d a-x/(d.totient:ℝ)|/√x ≤ √x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi19 hGRH hd3 hd19 hpf ha hc2 hc32 hx3e11 TH PN hT2 hT8 hPN hlow;dsimp only at hcore;have hph_pos:(0:ℝ)<(d.totient:ℝ):=by
  have:=totient_ge_two_of_three_le hd3;exact_mod_cast (by omega:0<d.totient)
 have hsh:(c:ℝ)+2*(c:ℝ)^2/√x ≤ (c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ):=by
  have h1:2*(c:ℝ)^2/√x≤2*(c:ℝ)^2/(Nat.sqrt A:ℝ) := div_le_div_of_nonneg_left (by positivity) hsA_pos hsx_ge_sA
  linarith only[h1]
 have hz:=zetaTerm_le_box hA hxA_R hxB_R hc2 hc32;have hs:=hsum_le x hxA_R hxB_R;have hcomb:(((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/(d.totient:ℝ) ≤ (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box) / (d.totient:ℝ) := div_le_div_of_nonneg_right (by linarith only[hsh,hz,hs]) hph_pos.le
 have htgt:(Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000)) ≤ √x/(840*Real.log x) := div_le_div₀ (Real.sqrt_nonneg x) hsx_ge_sA (by positivity) (by linarith only[hlogx_hi])
 linarith only[hcore,hcomb,hnum,htgt]
end SharpNineteen
end
end

section
noncomputable section
namespace BoxesNineteen
open Complex Real Finset Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
def box (A B q K P : ℕ) : ℝ := (K:ℝ)*SharpNineteen.chiTermBox19 A B 32 q 20+1.001*(P:ℝ)
theorem factor {x : ℝ} (hx : 300000000000≤x) :
    Real.exp (32/√x/2)*(1+(32/√x)^2/32) ≤ 1.001 := by
  have hs : 540000≤√x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have sd : 32/√x ≤ 1/16000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have sd0 : 0≤32/√x := by positivity
  have sq : (32/√x)^2 ≤ (1/16000:ℝ)^2 := by gcongr
  have he:=exp_sub_one_le_of_nonneg_le_half (u:=32/√x/2) (by positivity) (by linarith)
  have eu : Real.exp (32/√x/2) ≤ 1.00004 := by nlinarith
  have f : 1+(32/√x)^2/32 ≤ 1.00001 := by linarith
  exact (mul_le_mul eu f (by positivity) (by norm_num)).trans (by norm_num)
theorem sum_box {q A B K P : ℕ} [NeZero q] (hq2 : 2≤q) (hq16 : q≤19)
    (hA : 300000000000≤A) (x : ℝ) (lo : (A:ℝ)≤x) (hi : x≤(B:ℝ))
    (fee : DirichletCharacter ℂ q→ℝ) (hc : ∀ χ : DirichletCharacter ℂ q,χ≠1 → χ.conductor=q)
    (hK : ((univ:Finset (DirichletCharacter ℂ q)).erase 1).card=K)
    (hnn : ∀ χ,0≤fee χ) (hp : ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,fee χ ≤ P) :
    ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,chiTermP x 32 χ.conductor 2 (fee χ) ≤ box A B q K P := by
  let F:Finset (DirichletCharacter ℂ q):=univ.erase 1
  have hterm:=SharpNineteen.term19 hA lo hi (c:=32) (by decide) (by decide) (q:=q) (pT:=20) hq2 hq16
      (by decide) (by decide) (by decide)
  rw [show ((20:ℕ):ℝ)/10=2 by norm_num] at hterm
  have scale:=factor ((show (300000000000:ℝ)≤(A:ℝ) by exact_mod_cast hA).trans lo)
  have one (χ) (h : χ∈F) : chiTermP x 32 χ.conductor 2 (fee χ) ≤ SharpNineteen.chiTermBox19 A B 32 q 20+1.001*fee χ := by
    rw [chiTermP,hc χ (Finset.ne_of_mem_erase h)]
    change chiTerm x 32 q 2+Real.exp (32/√x/2)*(1+(32/√x)^2/32)*fee χ ≤ _
    exact add_le_add hterm (mul_le_mul_of_nonneg_right scale (hnn χ))
  have b:=sum_le_sum one
  rw [sum_add_distrib,sum_const,←mul_sum,show F.card=K from hK,nsmul_eq_mul] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤1.001)))
end BoxesNineteen
end
end

section
noncomputable section
namespace ModNineteenCertified
open Classical Real Complex Finset RootsNineteen BoxesNineteen MassNineteen SharpNineteen
open Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
def reserveBox (A B c φ:ℕ) (S:ℝ):Prop :=
  (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S)/(φ:ℝ)+0.07 ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))
theorem from_sum_margin (hGRH:GRHHyp) {d a c A B φ:ℕ} [NeZero d] (hd3:3≤d) (hd19:d≤19) (hpf:d.primeFactors.card≤2) (ha:Nat.Coprime a d) (hc2:2≤c) (hc32:c≤32) (hA:300000000000≤A) (hφ:d.totient=φ) (TH PN:DirichletCharacter ℂ d→ℝ) (hT2:∀ χ,2≤TH χ) (hT8:∀ χ,TH χ≤8) (hPN:∀ χ,0≤PN χ) (hlow:∀ χ:DirichletCharacter ℂ d,χ≠1→∀ Z:Finset ℂ,∀ _:NeZero χ.conductor, (∀ s:ℂ,s∈Z↔0<s.re∧s.re<1∧|s.im|≤TH χ ∧ DirichletCharacter.LFunction χ.primitiveCharacter s=0) → ∑ z∈Z,(analyticOrderNatAt (DirichletCharacter.LFunction χ.primitiveCharacter) z:ℝ)/‖z‖ ≤ PN χ) {S_box:ℝ} (hsum_le:∀ x:ℝ,(A:ℝ)≤x→x≤(B:ℝ) → (∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))≤S_box) (hnum:(((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box)/(φ:ℝ)+0.07 ≤ (Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000))) : ∀ n:ℕ,A≤n→n≤B → |∑ m∈Finset.range (n+1) with m % d=a % d,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(φ:ℝ)|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)):=by
 intro n hxA hxB;subst hφ;rw[← psiAP_nat_eq_range];set x:ℝ:=(n:ℝ);have hxA_R:(A:ℝ)≤x:=by dsimp [x];exact_mod_cast hxA
 have hxB_R:x≤(B:ℝ):=by dsimp [x];exact_mod_cast hxB
 have hx3e11:(300000000000:ℝ)≤x := (by exact_mod_cast hA:(300000000000:ℝ)≤(A:ℝ)).trans hxA_R
 have hx0:0<x:=by linarith only[hx3e11]
 have hsA_ge:(547722:ℝ)≤(Nat.sqrt A:ℝ):=by exact_mod_cast Nat.le_sqrt.mpr (by omega)
 have hsA_pos:(0:ℝ)<(Nat.sqrt A:ℝ):=by linarith only[hsA_ge]
 have hsx_ge_sA:(Nat.sqrt A:ℝ)≤√x := (isqrt_le_sqrt A).trans (Real.sqrt_le_sqrt hxA_R);have hsx_pos:0<√x:=lt_of_lt_of_le hsA_pos hsx_ge_sA;have hlogx_hi:Real.log x≤(logHi B:ℝ)/1000000 := (Real.log_le_log hx0 hxB_R).trans (logLo_le_log_le_logHi (by omega:1≤B)).2
 have hlogx_pos:0<Real.log x:=Real.log_pos (by linarith only[hx3e11])
 suffices hdiv:|psiAP x d a-x/(d.totient:ℝ)|/√x+0.07 ≤ √x/(840*Real.log x) by
  have hmul:=mul_le_mul_of_nonneg_right hdiv hsx_pos.le;rw[add_mul,div_mul_cancel₀ _ hsx_pos.ne'] at hmul;refine hmul.trans_eq ?_;have hsq:√x*√x=x:=Real.mul_self_sqrt hx0.le;field_simp[hlogx_pos.ne'];nlinarith only[hsq]
 have hcore:=psi19 hGRH hd3 hd19 hpf ha hc2 hc32 hx3e11 TH PN hT2 hT8 hPN hlow;dsimp only at hcore;have hph_pos:(0:ℝ)<(d.totient:ℝ):=by
  have:=totient_ge_two_of_three_le hd3;exact_mod_cast (by omega:0<d.totient)
 have hsh:(c:ℝ)+2*(c:ℝ)^2/√x ≤ (c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ):=by
  have h1:2*(c:ℝ)^2/√x≤2*(c:ℝ)^2/(Nat.sqrt A:ℝ) := div_le_div_of_nonneg_left (by positivity) hsA_pos hsx_ge_sA
  linarith only[h1]
 have hz:=zetaTerm_le_box hA hxA_R hxB_R hc2 hc32;have hs:=hsum_le x hxA_R hxB_R;have hcomb:(((c:ℝ)+2*(c:ℝ)^2/√x)+zetaTerm x c + ∑ χ∈(Finset.univ:Finset (DirichletCharacter ℂ d)).erase 1, chiTermP x c χ.conductor (TH χ) (PN χ))/(d.totient:ℝ) ≤ (((c:ℝ)+2*(c:ℝ)^2/(Nat.sqrt A:ℝ))+zetaTermBox A B c+S_box) / (d.totient:ℝ) := div_le_div_of_nonneg_right (by linarith only[hsh,hz,hs]) hph_pos.le
 have htgt:(Nat.sqrt A:ℝ)/(840*((logHi B:ℝ)/1000000)) ≤ √x/(840*Real.log x) := div_le_div₀ (Real.sqrt_nonneg x) hsx_ge_sA (by positivity) (by linarith only[hlogx_hi])
 linarith only[hcore,hcomb,hnum,htgt]
end ModNineteenCertified
end
noncomputable section
namespace ModNineteenCertified
open Real Complex Finset RootsNineteen BoxesNineteen MassNineteen SharpNineteen Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
theorem checked_box {A B : ℕ} (start : 300000000000≤A) (budget : reserveBox A B 32 18 (box A B 19 17 79))
    (a n : ℕ) (ha : a.Coprime 19) (lo : A≤n) (hi : n≤B) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/18|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  have pf : (Nat.primeFactors 19).card≤2 := by rw [Nat.Prime.primeFactors (by decide : Nat.Prime 19)];decide
  have card : ((univ:Finset Ch).erase 1).card=17 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,←Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity];decide
  exact from_sum_margin LFunction_ne_zero_of_half_lt_re (d:=19) (a:=a) (c:=32) (A:=A) (B:=B) (φ:=18)
    (by decide) (by decide) pf ha (by decide) (by decide) start (by decide)
    (fun _=>2) (fun χ=>fee (label χ)) (fun _=>le_rfl) (fun _=>by norm_num) (fun χ=>fee_nn _)
    (hlow LFunction_ne_zero_of_half_lt_re) (fun x l u=>by convert sum_box (K:=17) (P:=79) (by decide) (by decide) start x l u (fun χ=>fee (label χ)) (fun _ h=>cond h) card (fun χ=>fee_nn (label χ)) total using 1; exact Finset.sum_congr (Finset.ext (by simp)) (fun _ _=>rfl)) budget n lo hi
theorem margin0 : reserveBox 595000000000 600000000000 32 18 (BoxesNineteen.box 595000000000 600000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin1 : reserveBox 600000000000 627000000000 32 18 (BoxesNineteen.box 600000000000 627000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin2 : reserveBox 627000000000 791000000000 32 18 (BoxesNineteen.box 627000000000 791000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem margin3 : reserveBox 791000000000 1000000000000 32 18 (BoxesNineteen.box 791000000000 1000000000000 19 17 79) := by
  norm_num [reserveBox,BoxesNineteen.box,zetaTermBox,SharpNineteen.chiTermBox19,logLo,logHi,Nat.sqrt]
theorem reserved (a n:ℕ) (ha:a.Coprime 19) (lo:595000000000≤n) (hi:n≤1000000000000) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/18|+0.07*√(n:ℝ)≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  by_cases t0 : n≤600000000000
  · exact checked_box (by decide) margin0 a n ha (by omega) t0
  by_cases t1 : n≤627000000000
  · exact checked_box (by decide) margin1 a n ha (by omega) t1
  by_cases t2 : n≤791000000000
  · exact checked_box (by decide) margin2 a n ha (by omega) t2
  exact checked_box (by decide) margin3 a n ha (by omega) hi

theorem actual (a n : ℕ) (ha : a.Coprime 19) (lo : 595000000000 ≤ n) (hi : n ≤ 1000000000000) :
    |∑ m∈Finset.range (n+1) with m % 19=a % 19,ArithmeticFunction.vonMangoldt m - (n:ℝ)/(19:ℕ).totient|≤(n:ℝ)/(840*Real.log (n:ℝ)) := by
  have h:=reserved a n ha lo hi
  rw [show (19:ℕ).totient=18 by decide, Nat.cast_ofNat]
  linarith only [h,mul_nonneg (by norm_num : (0:ℝ)≤0.07) (Real.sqrt_nonneg n)]

end ModNineteenCertified
end
end
