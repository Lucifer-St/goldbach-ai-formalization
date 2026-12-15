import RadiusLoss
import RadiusExceptions

/-! A quantitative leading term at centre one. The proof uses only the
    existing six-test sieve, not the eight-test estimate of the manuscript. -/

open Finset Filter PredecessorRadii RadiusLoss
open scoped Classical
namespace RadiusAsymptotic
noncomputable section

def M (n : ℕ) : ℝ := (reps n).card
def D (n : ℕ) : ℝ := (radii (prev n)).card
def L (n : ℕ) : ℝ := Real.log ((2*n:ℕ):ℝ)
def P (n : ℕ) : ℝ := energy (prev n)
def J (n : ℕ) : ℝ := loss (prev n)

theorem finite_bounds (n : ℕ) :
    2*D n ≤ (M n)^2 + M n ∧ 4*J n ≤ P n ∧
    4*(M n)^2 ≤ 8*D n + P n := by
  obtain ⟨h1,h2,_,h4⟩ := bounds (prev n)
  rw [prev_card] at h1 h4
  unfold D M J P
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h4⟩

theorem sieve : ∀ᶠ n : ℕ in atTop,
    P n * L n ^ (19/4:ℝ) ≤ 5920*(n:ℝ)^2 := by
  filter_upwards [collision_bound,logarithm.eventually (eventually_gt_atTop 0)] with n h hl
  have hl' : 0 < L n := hl
  change P n * (L n)^6 ≤ 1480 * ((2*n:ℕ):ℝ)^2 * L n * L n^(1/4:ℝ) at h
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  have he : L n^(19/4:ℝ) * L n * L n^(1/4:ℝ) = L n^6 := by
    rw [← Real.rpow_add_one hl'.ne',← Real.rpow_add hl',← Real.rpow_natCast (L n) 6]
    norm_num
  apply le_of_mul_le_mul_right _ (mul_pos hl' (Real.rpow_pos_of_pos hl' (1/4:ℝ)))
  calc
    _ = P n * (L n^(19/4:ℝ) * L n * L n^(1/4:ℝ)) := by ring
    _ = P n * L n^6 := by rw [he]
    _ ≤ _ := h
    _ = _ := by ring

/-- Every sufficiently large target, with no lower bound assumed on M. -/
theorem loss_upper : ∀ᶠ n : ℕ in atTop,
    J n ≤ 1480*(n:ℝ)^2 / L n^(19/4:ℝ) := by
  filter_upwards [sieve,logarithm.eventually (eventually_gt_atTop 0)] with n h hl
  have hl' : 0 < L n := hl
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl' _)]
  linarith only [h,mul_le_mul_of_nonneg_right (finite_bounds n).2.1
    (Real.rpow_nonneg hl'.le (19/4:ℝ))]

theorem log_small : ∀ᶠ n : ℕ in atTop, L n^(11/4:ℝ) ≤ (n:ℝ)/100000 := by
  have h := (isLittleO_log_rpow_rpow_atTop (11/4:ℝ)
    (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero
  have hd := h.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp tend_double)
  filter_upwards [hd.eventually_lt_const (by norm_num : (0:ℝ)<1/200000),
    eventually_gt_atTop (0:ℕ)] with n hn hp
  change L n^(11/4:ℝ) / ((2*n:ℕ):ℝ)^(1:ℝ) < 1/200000 at hn
  rw [Real.rpow_one,Nat.cast_mul,Nat.cast_ofNat,div_lt_iff₀ (by positivity)] at hn
  linarith only [hn]

theorem estimate {x t p d l : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (hl : 0 < l)
    (h1 : 2*d ≤ t^2+t) (h2 : 4*t^2 ≤ 8*d+p)
    (hs : p*l^(19/4:ℝ) ≤ 5920*x^2)
    (hg : l^(11/4:ℝ) ≤ x/100000) (hm : x/100000 < t*l^2) :
    0 < t ∧ |2*d/t^2-1| ≤ 14800000000000/l^(3/4:ℝ) := by
  have hr := Real.rpow_pos_of_pos hl (3/4:ℝ)
  have hrt : l^(3/4:ℝ) ≤ t := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 2)
    rw [← Real.rpow_natCast l 2,← Real.rpow_add hl]
    norm_num
    exact hg.trans hm.le
  have ht' := hr.trans_le hrt
  have hps : p*l^(3/4:ℝ) ≤ 59200000000000*t^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 4)
    have he : l^(3/4:ℝ)*l^4 = l^(19/4:ℝ) := by
      rw [← Real.rpow_natCast l 4,← Real.rpow_add hl]
      norm_num
    have hxt : x ≤ 100000*t*l^2 := by linarith only [hm]
    calc
      _ = p*l^(19/4:ℝ) := by rw [mul_assoc,he]
      _ ≤ 5920*x^2 := hs
      _ ≤ 5920*(100000*t*l^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxt 2) (by norm_num)
      _ = _ := by ring
  refine ⟨ht',?_⟩
  have ht2 : 0 < t^2 := by positivity
  rw [show 2*d/t^2-1 = (2*d-t^2)/t^2 by rw [sub_div,div_self ht2.ne'],
    abs_div,abs_of_pos ht2,div_le_div_iff₀ ht2 hr,← abs_of_pos hr,← abs_mul,abs_le]
  constructor
  · linarith only [hps,mul_le_mul_of_nonneg_right h2 hr.le]
  · linarith only [mul_le_mul_of_nonneg_right h1 hr.le,
      mul_le_mul_of_nonneg_left hrt ht,ht2]

def leading (n : ℕ) : Prop :=
  0 < M n ∧ |2*D n/(M n)^2-1| ≤ 14800000000000 / L n^(3/4:ℝ)

theorem dense_leading : ∀ᶠ n : ℕ in atTop, (n:ℝ)/100000 < M n * L n^2 → leading n := by
  filter_upwards [sieve,log_small,logarithm.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0:ℕ)] with n hs hg hl hp
  exact estimate (t := M n) (l := L n) (p := P n) (d := D n)
    (by exact_mod_cast hp : (0:ℝ)<n) (Nat.cast_nonneg _) hl
    (finite_bounds n).1 (finite_bounds n).2.2 hs hg

/-- At centre one, every fixed logarithmic saving holds for the exceptional set,
    and the good targets have a quantitative error with exponent 3/4. -/
theorem leading_term_polylog (A : ℝ) (hA : 0 < A) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((RadiusExceptions.exceptions (fun n => ¬ leading n) X).card:ℝ) ≤
        (X:ℝ)*(Real.log (X:ℝ))^(-A) := by
  refine RadiusExceptions.exceptions_polylog (fun n => ¬ leading n) ?_ A hA
  filter_upwards [dense_leading] with n h
  exact fun hn => le_of_not_gt (mt h hn)

theorem almost_all (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((RadiusExceptions.exceptions (fun n =>
        ¬ (0 < M n ∧ |2*D n/(M n)^2-1| < δ)) X).card:ℝ) ≤
        (X:ℝ)*(Real.log (X:ℝ))^(-A) := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp logarithm
  refine RadiusExceptions.exceptions_polylog
    (fun n => ¬ (0 < M n ∧ |2*D n/(M n)^2-1| < δ)) ?_ A hA
  filter_upwards [dense_leading,hlim.eventually (eventually_gt_atTop (14800000000000/δ))]
    with n hd h
  intro hn
  by_contra! hs
  obtain ⟨hm,he⟩ := hd hs
  apply hn
  refine ⟨hm,he.trans_lt ?_⟩
  have hp : 14800000000000/δ < L n^(3/4:ℝ) := h
  rw [div_lt_iff₀ hδ] at hp
  have hr : 0 < L n^(3/4:ℝ) := lt_trans (by positivity : (0:ℝ)<14800000000000/δ) h
  rw [div_lt_iff₀ hr,mul_comm]
  exact hp

end
end RadiusAsymptotic

#print axioms RadiusAsymptotic.loss_upper
#print axioms RadiusAsymptotic.leading_term_polylog
#print axioms RadiusAsymptotic.almost_all
