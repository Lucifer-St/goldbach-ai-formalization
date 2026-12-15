import RadiusAsymptotic
import RadiusShift
import RadiusMirror

/-! Simultaneous leading terms for all integral centres in [0,N].
    This is a weaker rate than in the paper, with no singular-series input. -/

open Finset Filter
open scoped Classical
open PredecessorRadii (reps radii logarithm)
open RadiusShift (coords)
open RadiusMirror (mirror)
open RadiusAsymptotic (L M)
namespace RadiusUniform
noncomputable section

def K (n h : ℕ) : ℝ := (coords n h).card
def D (n h : ℕ) : ℝ := (radii (coords n h)).card
def P (n h : ℕ) : ℝ := RadiusLoss.energy (coords n h)
def J (n h : ℕ) : ℝ := RadiusLoss.loss (coords n h)
def B (n h : ℕ) : ℝ := (mirror n h).card

theorem sizes (n h : ℕ) : M n ≤ 2*K n h ∧ K n h ≤ M n ∧ M n ≤ K n h + B n h := by
  let A := coords n h
  have hu : reps n ⊆ A.image (fun r => h+r) ∪ A.image (fun r => h-r) := by
    intro p hp
    have hr : Nat.dist p h ∈ A := mem_image_of_mem _ hp
    rcases le_total h p with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨_,hr,by unfold Nat.dist; omega⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨_,hr,by unfold Nat.dist; omega⟩)
  have h1 : (reps n).card ≤ 2*A.card := by
    rw [two_mul]
    exact (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  have h2 : A.card ≤ (reps n).card := card_image_le
  let S := reps n \ mirror n h
  have hinj : Set.InjOn (fun p => Nat.dist p h) (S : Set ℕ) := by
    intro p hp q hq he
    obtain ⟨hp,hpm⟩ := mem_sdiff.mp hp
    obtain ⟨hq,_⟩ := mem_sdiff.mp hq
    change p-h+(h-p) = q-h+(h-q) at he
    by_contra hn
    apply hpm
    exact mem_filter.mpr ⟨hp,by omega,by rw [show 2*h-p=q by omega]; exact hq⟩
  have hc : S.card ≤ A.card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card (image_subset_image sdiff_subset)
  have h3 : (reps n).card ≤ A.card + (mirror n h).card := by
    have hsub : reps n ⊆ S ∪ mirror n h := by
      intro p hp
      by_cases hm : p ∈ mirror n h
      · exact mem_union_right _ hm
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hm⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hc _))
  unfold M K B
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h3⟩

theorem midpoint (n h : ℕ) (he : 2*h=n) : 2*K n h ≤ M n+1 := by
  let U := (reps n).filter fun p => h ≤ p
  let V := (reps n).filter fun p => p ≤ h
  have href (p : ℕ) (hp : p ∈ reps n) : n-p ∈ reps n ∧ Nat.dist (n-p) h = Nat.dist p h := by
    obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hp
    have := ha.two_le
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,hb,?_⟩,by unfold Nat.dist; omega⟩
    rwa [show n-(n-p)=p by omega]
  have hu : coords n h ⊆ U.image (fun p => Nat.dist p h) := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    rcases le_total h p with h1|h1
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h1⟩,rfl⟩
    · obtain ⟨hp',hr⟩ := href p hp
      exact mem_image.mpr ⟨n-p,mem_filter.mpr ⟨hp',by omega⟩,hr⟩
  have hv : coords n h ⊆ V.image (fun p => Nat.dist p h) := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    rcases le_total p h with h1|h1
    · exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h1⟩,rfl⟩
    · obtain ⟨hp',hr⟩ := href p hp
      exact mem_image.mpr ⟨n-p,mem_filter.mpr ⟨hp',by omega⟩,hr⟩
  have hi : (U ∩ V).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    simp only [U,V,mem_inter,mem_filter] at hx hy
    omega
  have hc : (U ∪ V).card ≤ (reps n).card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h1 : (coords n h).card ≤ U.card := (card_le_card hu).trans card_image_le
  have h2 : (coords n h).card ≤ V.card := (card_le_card hv).trans card_image_le
  have := card_union_add_card_inter U V
  have h3 : 2*(coords n h).card ≤ (reps n).card+1 := by omega
  unfold K M
  exact_mod_cast h3

theorem energy_bound : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n →
    P n h * L n ^ (19/4:ℝ) ≤ 47360*(n:ℝ)^2 := by
  filter_upwards [RadiusShift.collision_bound,logarithm.eventually (eventually_gt_atTop 0)]
    with n hS hl
  intro h hh
  have hl' : 0 < L n := hl
  have hy : P n h * (L n)^6 ≤ 11840 * ((2*n:ℕ):ℝ)^2 * L n * L n^(1/4:ℝ) := hS h hh
  rw [Nat.cast_mul,Nat.cast_ofNat] at hy
  have he : L n^(19/4:ℝ) * L n * L n^(1/4:ℝ) = L n^6 := by
    rw [← Real.rpow_add_one hl'.ne',← Real.rpow_add hl',← Real.rpow_natCast (L n) 6]
    norm_num
  apply le_of_mul_le_mul_right _ (mul_pos hl' (Real.rpow_pos_of_pos hl' (1/4:ℝ)))
  calc
    _ = P n h * (L n^(19/4:ℝ) * L n * L n^(1/4:ℝ)) := by ring
    _ = P n h * L n^6 := by rw [he]
    _ ≤ _ := hy
    _ = _ := by ring

theorem comb (n h : ℕ) :
    2*D n h ≤ (K n h)^2 + K n h ∧ 4*J n h ≤ P n h ∧
    4*(K n h)^2 ≤ 8*D n h + P n h := by
  obtain ⟨h1,h2,_,h4⟩ := RadiusLoss.bounds (coords n h)
  unfold D K J P
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2,by exact_mod_cast h4⟩

theorem loss_upper : ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, h ≤ n →
    J n h ≤ 11840*(n:ℝ)^2 / L n^(19/4:ℝ) := by
  filter_upwards [energy_bound,logarithm.eventually (eventually_gt_atTop 0)] with n hs hl
  intro h hh
  have hl' : 0 < L n := hl
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hl' _)]
  linarith only [hs h hh,mul_le_mul_of_nonneg_right (comb n h).2.1
    (Real.rpow_nonneg hl'.le (19/4:ℝ))]

def rate (l : ℝ) := 500000000000000/l^(3/4:ℝ)

private theorem relative {a b l : ℝ} (hb : 0 < b) (hl : 0 < l)
    (h : |(a-b)*l^(3/4:ℝ)| ≤ 500000000000000*b) :
    |a/b-1| ≤ rate l := by
  have hq := Real.rpow_pos_of_pos hl (3/4:ℝ)
  unfold rate
  rw [show a/b-1 = (a-b)/b by rw [sub_div,div_self hb.ne'],abs_div,abs_of_pos hb,
    div_le_div_iff₀ hb hq,← abs_of_pos hq,← abs_mul]
  exact h

def good (n : ℕ) : Prop := 0 < M n ∧ ∀ h : ℕ, h ≤ n →
    0 < K n h ∧ |2*D n h/(K n h)^2-1| ≤ rate (L n) ∧
    (2*h = n → |8*D n h/(M n)^2-1| ≤ rate (L n)) ∧
    (2*h ≠ n → |2*D n h/(M n)^2-1| ≤ rate (L n))

set_option maxHeartbeats 1200000 in
theorem dense : ∀ᶠ n : ℕ in atTop, (n:ℝ)/100000 < M n * L n^2 → good n := by
  filter_upwards [energy_bound,RadiusAsymptotic.log_small,
    logarithm.eventually (eventually_ge_atTop 1), RadiusMirror.four_test] with n hs hg hl hF
  intro hm
  have hl1 : 1 ≤ L n := hl
  have hl' : 0 < L n := zero_lt_one.trans_le hl1
  let q := L n^(3/4:ℝ)
  have hq : 1 ≤ q := Real.one_le_rpow hl1 (by norm_num)
  have hq' := zero_lt_one.trans_le hq
  have hqm : q ≤ M n := by
    apply le_of_mul_le_mul_right _ (pow_pos hl' 2)
    have hq2 : q * L n^2 = L n^(11/4:ℝ) := by
      unfold q
      rw [← Real.rpow_natCast (L n) 2,← Real.rpow_add hl']
      norm_num
    exact hq2.le.trans (hg.trans hm.le)
  have hm' := hq'.trans_le hqm
  have hm2 := pow_pos hm' 2
  have hm1 : 1 ≤ M n := hq.trans hqm
  have hqm2 : M n*q ≤ (M n)^2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hqm hm'.le
  have hn : (n:ℝ) ≤ 100000*M n*L n^2 := by linarith only [hm]
  refine ⟨hm',?_⟩
  intro h hh
  obtain ⟨hlo,hhi,hb⟩ := sizes n h
  obtain ⟨h1,_,h2⟩ := comb n h
  have hk : 0 < K n h := by linarith only [hm',hlo]
  have hk2 := pow_pos hk 2
  have hlo2 : M n^2 ≤ 4*K n h^2 := by
    linarith only [pow_le_pow_left₀ hm'.le hlo 2]
  have hhi2 := pow_le_pow_left₀ hk.le hhi 2
  have hp : P n h*q ≤ 473600000000000*M n^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl' 4)
    have he : q*(L n)^4 = L n^(19/4:ℝ) := by
      unfold q
      rw [← Real.rpow_natCast (L n) 4,← Real.rpow_add hl']
      norm_num
    calc
      _ = P n h*L n^(19/4:ℝ) := by rw [mul_assoc,he]
      _ ≤ _ := hs h hh
      _ ≤ 47360*(100000*M n*L n^2)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2) (by norm_num)
      _ = _ := by ring
  have hkq := mul_le_mul_of_nonneg_right hhi hq'.le
  have hu := mul_le_mul_of_nonneg_right h1 hq'.le
  have hd := mul_le_mul_of_nonneg_right h2 hq'.le
  refine ⟨hk,relative hk2 hl' ?_,?_,?_⟩
  · rw [abs_le]
    change -(500000000000000*K n h^2) ≤ (2*D n h-K n h^2)*q ∧
      (2*D n h-K n h^2)*q ≤ 500000000000000*K n h^2
    constructor
    · linarith only [hp,hd,hlo2,hk2]
    · linarith only [hu,hkq,hqm2,hlo2,hk2]
  · intro he
    have hc := midpoint n h he
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2*K n h) hc 2
    have he1 : 8*D n h ≤ M n^2+7*M n := by linarith only [hsq,h1,hhi,hm1]
    refine relative hm2 hl' ?_
    rw [abs_le]
    change -(500000000000000*M n^2) ≤ (8*D n h-M n^2)*q ∧
      (8*D n h-M n^2)*q ≤ 500000000000000*M n^2
    constructor
    · linarith only [hp,hd,mul_le_mul_of_nonneg_right hlo2 hq'.le,hm2]
    · linarith only [mul_le_mul_of_nonneg_right he1 hq'.le,hqm2,hm2]
  · intro he
    have htest : B n h*L n^4 ≤ 2*(n:ℝ)*L n^(1/4:ℝ) := hF h hh he
    have hbi : B n h*q ≤ 200000*M n := by
      apply le_of_mul_le_mul_right _ (pow_pos hl' 3)
      have hsplit : q*L n^(1/4:ℝ) = L n := by
        unfold q
        rw [← Real.rpow_add hl']
        norm_num
      have ht : (n:ℝ) ≤ 100000*M n*L n^2 := hn
      have ht' := mul_le_mul_of_nonneg_right ht hl'.le
      have ha : B n h*L n^4*q ≤ 2*(n:ℝ)*L n := by
        refine (mul_le_mul_of_nonneg_right htest hq'.le).trans_eq ?_
        calc
          _ = 2*(n:ℝ)*(q*L n^(1/4:ℝ)) := by ring
          _ = _ := by rw [hsplit]
      have hb0 : 0 ≤ B n h := Nat.cast_nonneg _
      have hh' : B n h*q*L n^3 ≤ B n h*q*L n^4 := by
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hl1 (by decide : (3:ℕ) ≤ 4)) (mul_nonneg hb0 hq'.le)
      linarith only [ha,ht',hh']
    have hgap : M n^2 ≤ K n h^2+2*M n*B n h := by
      linarith only [sq_nonneg (M n-K n h),mul_le_mul_of_nonneg_left hb hm'.le]
    refine relative hm2 hl' ?_
    rw [abs_le]
    change -(500000000000000*M n^2) ≤ (2*D n h-M n^2)*q ∧
      (2*D n h-M n^2)*q ≤ 500000000000000*M n^2
    constructor
    · linarith only [hd,hp,mul_le_mul_of_nonneg_right hgap hq'.le,
        mul_le_mul_of_nonneg_left hbi hm'.le,hm2]
    · linarith only [hu,hkq,hqm2,mul_le_mul_of_nonneg_right hhi2 hq'.le,hm2]

theorem uniform_polylog (A : ℝ) (hA : 0 < A) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ((RadiusExceptions.exceptions (fun n => ¬ good n) X).card:ℝ) ≤
        (X:ℝ)*(Real.log (X:ℝ))^(-A) := by
  refine RadiusExceptions.exceptions_polylog (fun n => ¬ good n) ?_ A hA
  filter_upwards [dense] with n h
  exact fun hn => le_of_not_gt (mt h hn)

end
end RadiusUniform

#print axioms RadiusUniform.loss_upper
#print axioms RadiusUniform.uniform_polylog
