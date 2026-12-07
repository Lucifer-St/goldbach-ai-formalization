import Mathlib
import Main
import Conjectures.Cuts.Taskdda15d2a3c0302f0daf61302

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
