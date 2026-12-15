import ExactShell

/-! Paper E §7. A direct two-coordinate proof of the full exponential
estimate. The Krawtchouk recurrence is nonexpansive in the shorter
coordinate up to the diagonal. Duality and reflection cover the square. -/

open Finset
namespace PrimeShell
noncomputable section
variable {k j m r : ℕ} {t : ℝ}

lemma row_sum (hj : j ≤ k) (hm : m ≤ k) :
    (∑ s ∈ layer k m, ∑ a ∈ layer k j, χ a s) =
      (k.choose m : ℝ) * ((k.choose j : ℝ) * p k j m) := by
  calc
    _ = ∑ _s ∈ layer k m, (k.choose j : ℝ) * p k j m := by
      refine sum_congr rfl fun s hs => ?_
      have hcard := ((mem_layer _ _).mp hs).trans (rep_card hm).symm
      change K s j = _
      rw [K_eq s hj, P_radial hcard hj, p]
    _ = _ := by simp

theorem duality (hj : j ≤ k) (hm : m ≤ k) : p k j m = p k m j := by
  have hc : 0 < (k.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hd : 0 < (k.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  apply mul_left_cancel₀ hc.ne'
  apply mul_left_cancel₀ hd.ne'
  rw [← row_sum hj hm, mul_left_comm, ← row_sum hm hj, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => χ_swap _ _

lemma mirror_j (hj : j ≤ k) (m : ℕ) : |p k (k-j) m| = |p k j m| := by
  rw [p, p, P_reflect _ hj, abs_mul]
  simp

lemma mirror_m (hj : j ≤ k) (hm : m ≤ k) : |p k j (k-m)| = |p k j m| := by
  rw [duality hj (Nat.sub_le k m), mirror_j hm, duality hm hj]

/-- If j+1 ≤ min(m,k-m), the next term stays inside the common absolute
bound for its two predecessors. -/
lemma retain (s : Bits k) (hj : j+2 ≤ k)
    (hc : |(k:ℝ)-2*s.card| ≤ (k:ℝ)-2*(j+1)) {R : ℝ}
    (h0 : |P s j| ≤ R) (h1 : |P s (j+1)| ≤ R) : |P s (j+2)| ≤ R := by
  have hj' : (j:ℝ)+1 < k := by exact_mod_cast (show j+1 < k by omega)
  have hp := sub_pos.mpr hj'
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp, ← abs_mul, krawtchouk s hj, abs_of_pos hp]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < j+1 by positivity)]
  calc
    _ ≤ ((k:ℝ)-2*(j+1))*R + ((j:ℝ)+1)*R := by
      exact add_le_add (mul_le_mul hc h1 (abs_nonneg _) ((abs_nonneg _).trans hc))
        (mul_le_mul_of_nonneg_left h0 (by positivity))
    _ = _ := by ring

lemma ordered_decay (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hm : m ≤ k)
    (hl : t*k ≤ (m:ℝ)) (hh : t*k ≤ (k:ℝ)-m)
    (hcut : (4:ℝ)*r ≤ t*k) (hr : r ≤ j) (ha : j ≤ m) (hb : j ≤ k-m) :
    |p k j m| ≤ (1-t/2)^r := by
  let s := representative k m
  have hs : s.card = m := rep_card hm
  have hc : |(k:ℝ)-2*s.card| ≤ (1-2*t)*k := by
    rw [hs, abs_le]
    constructor <;> linarith
  have hq : 0 ≤ 1-t/2 := by linarith
  have small (n : ℕ) (hn : n ≤ k) (hn' : r ≤ n) (hn'' : n ≤ r+1) :
      |P s n| ≤ (1-t/2)^r := by
    have hnr : (n:ℝ) ≤ r+1 := by exact_mod_cast hn''
    refine (short_decay s ht ht' hc hn (by linarith)).trans ?_
    exact pow_le_pow_of_le_one hq (by linarith) hn'
  change |P s j| ≤ _
  induction j using Nat.twoStepInduction with
  | zero => exact small 0 (by omega) hr (by omega)
  | one => exact small 1 (by omega) hr (by omega)
  | more j ih0 ih1 =>
    by_cases hr' : r ≤ j
    · have h₁ : (j:ℝ)+1 ≤ m := by exact_mod_cast (show j+1 ≤ m by omega)
      have h₂ : (j:ℝ)+1+m ≤ k := by exact_mod_cast (show j+1+m ≤ k by omega)
      refine retain s (by omega) ?_ (ih0 hr' (by omega) (by omega))
        (ih1 (by omega) (by omega) (by omega))
      rw [hs, abs_le]
      constructor <;> linarith
    · exact small (j+2) (by omega) hr (by omega)

lemma half_decay (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hm : m ≤ k)
    (hl : t*k ≤ (m:ℝ)) (hh : t*k ≤ (k:ℝ)-m)
    (hcut : (4:ℝ)*r ≤ t*k) (hr : r ≤ j) (hj : 2*j ≤ k) :
    |p k j m| ≤ (1-t/2)^r := by
  have hjk : j ≤ k := by omega
  have flip (a : ℕ) (ha : a ≤ j) (hat : t*k ≤ (a:ℝ)) :
      |p k j a| ≤ (1-t/2)^r := by
    have haj : (a:ℝ) ≤ j := by exact_mod_cast ha
    have hj' : (2:ℝ)*j ≤ k := by exact_mod_cast hj
    have hr' : (r:ℝ) ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) r]
    rw [duality hjk (by omega : a ≤ k)]
    exact ordered_decay ht ht' hjk (by linarith) (by linarith) hcut
      (by exact_mod_cast hr') ha (by omega)
  by_cases ha : j ≤ m
  · by_cases hb : j ≤ k-m
    · exact ordered_decay ht ht' hm hl hh hcut hr ha hb
    · rw [← mirror_m hjk hm]
      exact flip (k-m) (by omega) (by rwa [Nat.cast_sub hm])
  · exact flip m (by omega) hl

/-- Uniform in the dimension, the level and the distance. Any integer r
up to all three cutoffs is allowed, with no division by k at k = 0. -/
theorem middle_decay (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hj : j ≤ k) (hm : m ≤ k)
    (hl : t*k ≤ (m:ℝ)) (hh : (m:ℝ) ≤ (1-t)*k)
    (hr : r ≤ j) (hr' : r ≤ k-j) (hcut : (4:ℝ)*r ≤ t*k) :
    |p k j m| ≤ Real.exp (-t*r/2) := by
  have hq : 0 ≤ 1-t/2 := by linarith
  have hq' : 1-t/2 ≤ Real.exp (-(t/2)) := by linarith [Real.add_one_le_exp (-(t/2))]
  have he : (1-t/2)^r ≤ Real.exp (-t*r/2) := by
    rw [show -t*r/2 = (r:ℝ)*(-(t/2)) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hq hq' r
  refine le_trans ?_ he
  by_cases h : 2*j ≤ k
  · exact half_decay ht ht' hm hl (by linarith) hcut hr h
  · rw [← mirror_j hj m]
    exact half_decay ht ht' hm hl (by linarith) hcut hr' (by omega)

def cutoff (k j : ℕ) (t : ℝ) := min (min j (k-j)) ⌊t*k/4⌋₊

theorem full_decay (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hj : j ≤ k) (hm : m ≤ k)
    (hl : t*k ≤ (m:ℝ)) (hh : (m:ℝ) ≤ (1-t)*k) :
    |p k j m| ≤ Real.exp (-t * cutoff k j t / 2) := by
  have hmin := min_le_left (min j (k-j)) ⌊t*k/4⌋₊
  refine middle_decay ht ht' hj hm hl hh (hmin.trans (min_le_left _ _))
    (hmin.trans (min_le_right _ _)) ?_
  have hc : (cutoff k j t : ℝ) ≤ ⌊t*k/4⌋₊ := by
    exact_mod_cast (min_le_right (min j (k-j)) ⌊t*k/4⌋₊)
  linarith [Nat.floor_le (show 0 ≤ t*k/4 by positivity)]

theorem long_sum (g : Bits k → ℝ) (mid : Finset ℕ)
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hj : j ≤ k)
    (hmid : ∀ m ∈ mid, m ≤ k ∧ t*k ≤ (m:ℝ) ∧ (m:ℝ) ≤ (1-t)*k) :
    |∑ m ∈ mid, W g m * p k j m| ≤
      (∑ m ∈ mid, W g m) * Real.exp (-t * cutoff k j t / 2) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm', hl, hh⟩ := hmid m hm
  have hW : 0 ≤ W g m := sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_mul, abs_of_nonneg hW]
  exact mul_le_mul_of_nonneg_left (full_decay ht ht' hj hm' hl hh) hW

end
end PrimeShell

#print axioms PrimeShell.duality
#print axioms PrimeShell.full_decay
#print axioms PrimeShell.long_sum
