import ExactShell

/-! An explicit pointwise comparison at distance four. The loss after
summation depends on the total mass, with no sieve estimate required. -/

open Finset Filter
open scoped Topology
namespace PrimeShell
noncomputable section
variable {k m : ℕ} {δ : ℝ}

def eigen (k m : ℕ) : ℝ := 1 - 2*(m:ℝ)/k
def den4 (x : ℝ) := x*(x-1)*(x-2)*(x-3)
def num4 (x z : ℝ) := x^4*z^4 - (6*x-8)*x^2*z^2 + 3*x*(x-2)

lemma den4_bounds {x : ℝ} (hx : 8 ≤ x) :
    0 < den4 x ∧ x^4*3/8 ≤ den4 x ∧ den4 x ≤ x^4 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x-1 := by linarith
  have h2 : 0 < x-2 := by linarith
  have h3 : 0 < x-3 := by linarith
  unfold den4
  refine ⟨by positivity, ?_, ?_⟩
  · calc
      _ ≤ x*(7*x/8)*(6*x/8)*(5*x/8) := by nlinarith [show 0 ≤ x^4 by positivity]
      _ ≤ _ := by gcongr <;> linarith
  · calc
      _ ≤ x*x*x*x := by gcongr <;> linarith
      _ = _ := by ring

lemma fourth_algebra {x z a b c : ℝ}
    (ha : (x-1)*a = x*z*z - 1)
    (hb : (x-2)*b = x*z*a - 2*z)
    (hc : (x-3)*c = x*z*b - 3*a) :
    den4 x * c = num4 x z := by
  unfold den4 num4
  linear_combination x*(x-1)*(x-2)*hc + x*(x-1)*(x*z)*hb + x*((x*z)^2-3*(x-2))*ha

theorem fourth_formula (hk : 8 ≤ k) (hm : m ≤ k) :
    p k 4 m = num4 k (eigen k m) / den4 k := by
  have hk' : (8:ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0:ℝ) < k := by linarith
  let s := representative k m
  have hs : s.card = m := rep_card hm
  have hz : P s 1 = eigen k m := by rw [P_one s (by omega), hs, eigen]
  have hl : (k:ℝ)-2*s.card = k*eigen k m := by
    rw [hs, eigen, mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
  have h2 := krawtchouk s (j := 0) (by omega)
  have h3 := krawtchouk s (j := 1) (by omega)
  have h4 := krawtchouk s (j := 2) (by omega)
  norm_num [hl, hz, P_zero] at h2 h3 h4
  rw [eq_div_iff (den4_bounds hk').1.ne', mul_comm]
  exact fourth_algebra h2 h3 h4

lemma fourth_comparison {x z : ℝ} (hx : 8 ≤ x) (hδ : 0 < δ) :
    (1-δ)*z^4 - 64/(δ*x^2) ≤ num4 x z / den4 x := by
  have h0 : 0 < x := by linarith
  obtain ⟨hd, hl, hu⟩ := den4_bounds hx
  have ht : (6*x-8)*x^2*z^2 ≤ (16*z^2/x)*den4 x := by
    calc
      _ ≤ (6*x)*x^2*z^2 := by gcongr; linarith
      _ = (16*z^2/x)*(x^4*3/8) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  have hn : 0 ≤ 3*x*(x-2) := mul_nonneg (by positivity) (by linarith)
  calc
    _ ≤ z^4 - 16*z^2/x := by
      field_simp
      nlinarith [sq_nonneg (δ*x*z^2-8)]
    _ ≤ _ := by
      rw [le_div_iff₀ hd, num4, sub_mul]
      linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ z^4 by positivity)]

/-- No upper bound on δ is needed. -/
theorem fourth_lower (hk : 8 ≤ k) (hm : m ≤ k) (hδ : 0 < δ) :
    (1-δ)*eigen k m ^ 4 - 64/(δ*(k:ℝ)^2) ≤ p k 4 m := by
  rw [fourth_formula hk hm]
  exact fourth_comparison (by exact_mod_cast hk) hδ

theorem fourth_sum (w : ℕ → ℝ) (hw : ∀ m ≤ k, 0 ≤ w m) (hk : 8 ≤ k) (hδ : 0 < δ) :
    (1-δ)*(∑ m ∈ range (k+1), w m * eigen k m ^ 4) -
      64*(∑ m ∈ range (k+1), w m)/(δ*(k:ℝ)^2) ≤
      ∑ m ∈ range (k+1), w m * p k 4 m := by
  rw [mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun m hm => ?_
  have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (fourth_lower hk hm' hδ) (hw m hm'))

theorem prime_fourth (hk : 8 ≤ k) (hδ : 0 < δ) :
    (1-δ)*(∑ m ∈ range (k+1), W (weight k) m * eigen k m ^ 4) -
      64*(∑ m ∈ range (k+1), W (weight k) m)/(δ*(k:ℝ)^2) ≤ primePairs k 4 := by
  rw [prime_spectrum (by omega : 4 ≤ k)]
  exact fourth_sum _ (fun m _ => sum_nonneg fun _ _ => sq_nonneg _) hk hδ

def avg (g : Bits k → ℝ) : ℝ := (∑ x ∈ cube k, g x) / (2:ℝ)^k

/-- Two steps of the single-bit walk in diagonal form. -/
def smooth2 (g : Bits k → ℝ) : Bits k → ℝ :=
  raw (fun s => fourier g s * eigen k s.card ^ 2)

lemma fourier_raw (g : Bits k → ℝ) (s : Bits k) : fourier (raw g) s = g s := by
  have h : raw (raw g) s = g s * (2:ℝ)^k := by
    change (∑ x ∈ cube k, raw g x * χ s x) = _
    simp_rw [χ_swap s]
    exact inversion g s
  rw [fourier, h, mul_div_cancel_right₀ _ (by positivity)]

theorem smooth_moment (g : Bits k → ℝ) :
    avg (fun x => smooth2 g x ^ 2) = ∑ m ∈ range (k+1), W g m * eigen k m ^ 4 := by
  rw [avg, ← parseval]
  refine sum_congr rfl fun m _ => ?_
  rw [W, W, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [smooth2, fourier_raw, (mem_layer _ _).mp hs]
  ring

def besselTest (y h : Bits k → ℝ) :=
  2 * avg y - avg (fun x => y x*h x)/2 - 1 + avg h/2 - avg (fun x => h x ^ 2)/16

theorem bessel (y h : Bits k → ℝ) : besselTest y h ≤ avg (fun x => y x ^ 2) := by
  have hsize : ((cube k).card:ℝ) = (2:ℝ)^k := by simp [cube]
  calc
    _ = avg (fun x => 2*y x - y x*h x/2 - 1 + h x/2 - h x^2/16) := by
      unfold besselTest avg
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul, hsize]
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine sum_le_sum fun x _ => ?_
      nlinarith [sq_nonneg (y x - (1-h x/4))]

theorem bessel_limit (y h : ∀ k, Bits k → ℝ)
    (hy : Tendsto (fun k => avg (y k)) atTop (𝓝 1))
    (hyh : Tendsto (fun k => avg (fun x => y k x*h k x)) atTop (𝓝 (-1/8)))
    (hh : Tendsto (fun k => avg (h k)) atTop (𝓝 0))
    (hh2 : Tendsto (fun k => avg (fun x => h k x ^ 2)) atTop (𝓝 (1/2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, 33/32 - ε ≤ avg (fun x => y k x ^ 2) := by
  have he : Tendsto (fun k => besselTest (y k) (h k)) atTop (𝓝 (33/32)) := by
    have hv := ((((hy.const_mul 2).sub (hyh.div_const 2)).sub_const 1).add
      (hh.div_const 2)).sub (hh2.div_const 16)
    norm_num at hv
    exact hv
  filter_upwards [he.eventually (lt_mem_nhds (sub_lt_self _ hε))] with k hk
  exact (le_of_lt hk).trans (bessel _ _)

lemma avg_eq (g : Bits k → ℝ) : avg g = fourier g ∅ := by
  simp [avg, fourier, raw, χ]

lemma smooth_mean (g : Bits k → ℝ) : avg (smooth2 g) = avg g := by
  rw [avg_eq, avg_eq, smooth2, fourier_raw]
  simp [eigen]

lemma weight_bounds (x : Bits k) :
    0 ≤ weight k x ∧ weight k x ≤ ((k:ℝ)+1)/2 := by
  let n := (words k).symm x
  have ht := WalshEndpoints.log_top n.isLt
  have hl := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  rw [Real.log_pow] at ht
  push_cast at ht
  change 0 ≤ WalshEndpoints.f n.val ∧ WalshEndpoints.f n.val ≤ _
  unfold WalshEndpoints.f
  split
  · constructor
    · linarith [ht.1]
    · nlinarith [ht.2, Nat.cast_nonneg (α := ℝ) k]
  · exact ⟨le_rfl, by positivity⟩

theorem prime_mean : Tendsto (fun k => avg (weight k)) atTop (𝓝 1) := by
  have h := prime_constant_limit.sqrt
  rw [Real.sqrt_one] at h
  refine h.congr' ?_
  filter_upwards with k
  have hp : 0 ≤ avg (weight k) :=
    div_nonneg (sum_nonneg fun x _ => (weight_bounds x).1) (by positivity)
  rw [W, layer, powersetCard_zero, sum_singleton, ← avg_eq, Real.sqrt_sq hp]

theorem mass_bound (hk : 1 ≤ k) :
    (∑ m ∈ range (k+1), W (weight k) m) ≤ k * avg (weight k) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [parseval, avg, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ((weight_bounds x).2.trans (by linarith)) (weight_bounds x).1

def stepped (k : ℕ) := smooth2 (weight k)

theorem conditional_fourth (h : ∀ k, Bits k → ℝ)
    (hyh : Tendsto (fun k => avg (fun x => stepped k x*h k x)) atTop (𝓝 (-1/8)))
    (hh : Tendsto (fun k => avg (h k)) atTop (𝓝 0))
    (hh2 : Tendsto (fun k => avg (fun x => h k x ^ 2)) atTop (𝓝 (1/2)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, 33/32 - ε ≤ primePairs k 4 := by
  have hy : Tendsto (fun k => avg (stepped k)) atTop (𝓝 1) := by
    simp_rw [stepped, smooth_mean]
    exact prime_mean
  let d := min (1/2) (ε/8)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd' : d ≤ 1/2 := min_le_left _ _
  have hde : d ≤ ε/8 := min_le_right _ _
  have ht : Tendsto (fun k : ℕ => (128/d)/(k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (8:ℕ),
    bessel_limit stepped h hy hyh hh hh2 (show 0 < ε/4 by positivity),
    prime_mean.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    ht.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with k hk hb hm ht'
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hmass := (mass_bound (show 1 ≤ k by omega)).trans
    (mul_le_mul_of_nonneg_left hm.le hk'.le)
  have hcost : 64*(∑ m ∈ range (k+1), W (weight k) m)/(d*(k:ℝ)^2) ≤ ε/4 := by
    calc
      _ ≤ 64*((k:ℝ)*2)/(d*(k:ℝ)^2) := by gcongr
      _ = (128/d)/(k:ℝ) := by field_simp; norm_num
      _ ≤ _ := ht'.le
  rw [stepped, smooth_moment] at hb
  apply le_trans _ (prime_fourth hk hd)
  have hmain := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1-d by linarith)
  nlinarith [mul_nonneg hd.le hε.le]

/-- The ordered count of odd prime words at the specified Hamming distance. -/
def pairCount (k j : ℕ) : ℕ :=
  ∑ x : Fin (2^k), ∑ y : Fin (2^k),
    if distance k x.val y.val = j ∧ (2*x.val+1).Prime ∧ (2*y.val+1).Prime then 1 else 0

def Bcount (k j : ℕ) : ℝ :=
  Real.log ((2:ℝ)^(k+1)) ^ 2 * pairCount k j /
    (4 * ((2:ℝ)^k * k.choose j))

theorem unweight_lower (k j : ℕ) : primePairs k j ≤ Bcount k j := by
  rw [primePairs, Bcount]
  conv_rhs => rw [← div_div, pairCount, Nat.cast_sum, mul_sum, sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun x _ => ?_
  rw [Nat.cast_sum, mul_sum, sum_div]
  refine sum_le_sum fun y _ => ?_
  by_cases hd : distance k x.val y.val = j
  · by_cases hx : (2*x.val+1).Prime
    · by_cases hy : (2*y.val+1).Prime
      · simp only [hd, hx, hy, WalshEndpoints.f, ite_true, true_and, Nat.cast_one, mul_one]
        have h1 := WalshEndpoints.log_top x.isLt
        have h2 := WalshEndpoints.log_top y.isLt
        have hh := mul_le_mul h1.2 h2.2 h2.1 (h1.1.trans h1.2)
        linarith
      · simp [WalshEndpoints.f, hy]
    · simp [WalshEndpoints.f, hx]
  · simp [hd]

theorem distance_four (h : ∀ k, Bits k → ℝ)
    (hyh : Tendsto (fun k => avg (fun x => stepped k x*h k x)) atTop (𝓝 (-1/8)))
    (hh : Tendsto (fun k => avg (h k)) atTop (𝓝 0))
    (hh2 : Tendsto (fun k => avg (fun x => h k x ^ 2)) atTop (𝓝 (1/2)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, 33/32 - ε ≤ Bcount k 4 := by
  filter_upwards [conditional_fourth h hyh hh hh2 hε] with k hk
  exact hk.trans (unweight_lower k 4)

end
end PrimeShell
#print axioms PrimeShell.fourth_formula
#print axioms PrimeShell.fourth_lower
#print axioms PrimeShell.fourth_sum
#print axioms PrimeShell.prime_fourth
#print axioms PrimeShell.smooth_moment
#print axioms PrimeShell.bessel_limit
#print axioms PrimeShell.prime_mean
#print axioms PrimeShell.mass_bound
#print axioms PrimeShell.unweight_lower
#print axioms PrimeShell.distance_four
