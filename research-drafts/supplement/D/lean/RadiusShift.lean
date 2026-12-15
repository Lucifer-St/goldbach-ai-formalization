import R5CircleDense

/-!
  All integral centres in Paper D. A distance x = |p-H| has a prime pair
  (x+z,N-x-z) for z equal to H or N-H, using reflection of the Goldbach set.
  Fix one of at most eight triples of such offsets before sieving three
  coordinates. Zero distances are allowed throughout the parametrization.

  This adapts the six-test argument of Haruka's R5CircleDense.lean, itself
  adapted from gfhdhytghd, f559beaba89ac2b55b0b36bbe8bd60060c76fe7d,
  CGandGameEngineLearner/goldbach-proofs (Apache 2.0). Common definitions,
  factoring, sums over directions and the one-dimensional sieve are imported.
-/

open Finset Filter
open scoped Classical
open PredecessorRadii (reps pairs proper squares radii orbit Quad shell canon gap
  factor_edges factor_eq sl Ix coeff delta excluded forbidden viable
  valid_forbidden exceptions exceptions_bound exception_of_hit
  Uset Vset Hset aggregate uniform_aggregate tend_double logarithm)
namespace RadiusShift
noncomputable section

abbrev Shift := ℕ × ℕ × ℕ
def coords (N H : ℕ) := (reps N).image (fun p => Nat.dist p H)
def offsets (N H : ℕ) : Finset ℕ := {H,N-H}
def choices (N H : ℕ) : Finset Shift :=
  offsets N H ×ˢ offsets N H ×ˢ offsets N H

def eligible (N z x : ℕ) : Prop := (x+z).Prime ∧ (N-(x+z)).Prime

theorem data {N H x : ℕ} (hH : H ≤ N) (hx : x ∈ coords N H) :
    x < N ∧ ∃ z ∈ offsets N H, eligible N z x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp,ha,hb⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hp
  have := ha.two_le
  have := hb.two_le
  unfold Nat.dist
  refine ⟨by omega, ?_⟩
  rcases le_total H p with h | h
  · refine ⟨H,mem_insert_self _ _,?_⟩
    unfold eligible
    rw [show p-H+(H-p)+H = p by omega]
    exact ⟨ha,hb⟩
  · refine ⟨N-H,by simp [offsets],?_⟩
    unfold eligible
    rw [show p-H+(H-p)+(N-H) = N-p by omega,show N-(N-p) = p by omega]
    exact ⟨hb,ha⟩

def rayOK (S : Shift) (N u v h g : ℕ) : Prop :=
  ∃ a b d : ℕ, eligible N S.1 a ∧ eligible N S.2.1 b ∧ eligible N S.2.2 d ∧
    2*a = h*v+g*u ∧ 2*b+g*v = h*u ∧ 2*d = h*u+g*v

def captured (N H : ℕ) (q : Quad) : Prop :=
  ∃ u v h g : ℕ, 0 < v ∧ v < u ∧ u^2 ≤ 2*N ∧ 0 < h ∧ h*u < 2*N ∧
    g*u < 2*N ∧ (∃ S ∈ choices N H, rayOK S N u v h g) ∧ q ∈ orbit (canon u v h g)

lemma swap_rows {N H a b c d : ℕ} (h : captured N H (shell c d a b)) :
    captured N H (shell a b c d) := by
  obtain ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hq⟩ := h
  refine ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  generalize canon u v h g = q at hq ⊢
  have hh : shell a b c d = (shell c d a b).swap := rfl
  rw [hh]
  simp only [orbit,mem_insert,mem_singleton] at hq ⊢
  rcases hq with hq | hq | hq | hq <;> rw [hq] <;> simp

lemma swap_both {N H a b c d : ℕ} (h : captured N H (shell d c b a)) :
    captured N H (shell a b c d) := by
  obtain ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hq⟩ := h
  refine ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  generalize canon u v h g = q at hq ⊢
  have hh : shell a b c d = ((shell d c b a).2.swap,(shell d c b a).1.swap) := rfl
  rw [hh]
  simp only [orbit,mem_insert,mem_singleton] at hq ⊢
  rcases hq with hq | hq | hq | hq <;> rw [hq] <;> simp
  exact Or.inr (Or.inl rfl)

lemma capture_frame {a b c d N H u v h g : ℕ}
    (ha : ∃ z ∈ offsets N H, eligible N z a) (hb : ∃ z ∈ offsets N H, eligible N z b) (hd : ∃ z ∈ offsets N H, eligible N z d)
    (hv : 0 < v) (hvu : v < u) (hu : u^2 ≤ 2*N) (hh : 0 < h)
    (hhu : h*u < 2*N) (hgu : g*u < 2*N)
    (e₁ : h*v + g*u = 2*a) (e₂ : h*u = d+b)
    (e₃ : g*v = d-b) (hbd : b < d) (e₄ : gap (h*v) (g*u) = 2*c) :
    captured N H (shell a b c d) := by
  refine ⟨u,v,h,g,hv,hvu,hu,hh,hhu,hgu,?_,?_⟩
  · obtain ⟨x,hx,hax⟩ := ha
    obtain ⟨y,hy,hby⟩ := hb
    obtain ⟨z,hz,hdz⟩ := hd
    exact ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,
      a,b,d,hax,hby,hdz,e₁.symm,by omega,by omega⟩
  · have he : shell a b c d = canon u v h g := by
      unfold canon
      rw [e₁,e₂,e₃,e₄]
      congr 1 <;> omega
    rw [he]
    exact mem_insert_self _ _

lemma capture_sorted {a b c d N H : ℕ} (hH : H ≤ N)
    (ha : a ∈ coords N H) (hb : b ∈ coords N H) (hc : c ∈ coords N H) (hd : d ∈ coords N H)
    (he : a^2+b^2=c^2+d^2) (hac : c < a) (hbd : b < d) (hsize : d-b < a-c) :
    captured N H (shell a b c d) := by
  obtain ⟨han,ha'⟩ := data hH ha
  obtain ⟨hbn,hb'⟩ := data hH hb
  obtain ⟨hcn,_⟩ := data hH hc
  obtain ⟨hdn,hd'⟩ := data hH hd
  obtain ⟨u,v,g,h,e₁,e₂,e₃,e₄⟩ := factor_edges (by omega : 0 < a-c) (factor_eq he hac hbd)
  have hg : 0 < g := Nat.pos_of_mul_pos_right (by omega : 0 < g*u)
  have hh : 0 < h := Nat.pos_of_mul_pos_right (by omega : 0 < h*u)
  have hv : 0 < v := Nat.pos_of_mul_pos_left (by omega : 0 < g*v)
  have hvu : v < u := Nat.lt_of_mul_lt_mul_left (by omega : g*v < g*u)
  have hgh : g < h := Nat.lt_of_mul_lt_mul_right (by omega : g*v < h*v)
  have hhu : h*u < 2*N := by omega
  by_cases h₀ : u^2 ≤ 2*N
  · exact capture_frame (g:=g) ha' hb' hd' hv hvu h₀ hh hhu (by omega)
      (by omega) (by omega) (by omega) hbd (by unfold gap; omega)
  · have hlt : h < u := Nat.lt_of_mul_lt_mul_right (by rw [← sq]; omega : h*u < u*u)
    have hsmall : h^2 ≤ 2*N := by
      rw [sq]
      exact (Nat.mul_le_mul_left _ hlt.le).trans hhu.le
    have hvg : v*h < 2*N := by rw [mul_comm]; omega
    have he' : u*h < 2*N := by rw [mul_comm]; exact hhu
    exact capture_frame (g:=v) ha' hb' hd' hg hgh hsmall (hv.trans hvu) he' hvg
      (by rw [mul_comm u g,mul_comm v h]; omega)
      (by rw [mul_comm]; omega) (by rw [mul_comm]; omega) hbd
      (by rw [mul_comm u g,mul_comm v h]; unfold gap; omega)

lemma capture_oriented {a b c d N H : ℕ} (hH : H ≤ N)
    (ha : a ∈ coords N H) (hb : b ∈ coords N H) (hc : c ∈ coords N H) (hd : d ∈ coords N H)
    (he : a^2+b^2=c^2+d^2) (hac : c < a) (hns : ¬ (b=c ∧ a=d)) :
    captured N H (shell a b c d) := by
  have hbd : b < d := by
    by_contra h
    have := Nat.pow_le_pow_left (le_of_not_gt h) 2
    have := Nat.pow_lt_pow_left hac (by decide : (2:ℕ) ≠ 0)
    omega
  have hne : a-c ≠ d-b := by
    intro h
    have h' := factor_eq he hac hbd
    rw [← h] at h'
    have := Nat.mul_left_cancel (show 0 < a-c by omega) h'
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · apply swap_both
    exact capture_sorted hH hd hc hb ha (by omega) hbd hac h
  · exact capture_sorted hH ha hb hc hd he hac hbd h

lemma all_captured {N H : ℕ} (hH : H ≤ N) {q : Quad} (hq : q ∈ proper (squares (coords N H))) :
    captured N H q := by
  rcases q with ⟨⟨x,y⟩,z,w⟩
  obtain ⟨h,hne,hns⟩ := mem_filter.mp hq
  obtain ⟨ht,he⟩ := mem_filter.mp h
  simp only [pairs,mem_product] at ht
  obtain ⟨⟨hx,hy⟩,hz,hw⟩ := ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hw
  change a^2+b^2=c^2+d^2 at he
  have hac : c ≠ a := by
    intro h
    subst c
    exact hne (Prod.ext rfl (Nat.add_left_cancel he).symm)
  have hn : ¬ (b=c ∧ a=d) := by
    rintro ⟨rfl,rfl⟩
    exact hns rfl
  rcases lt_or_gt_of_ne hac with h | h
  · exact capture_oriented hH ha hb hc hd he h hn
  · exact swap_rows (capture_oriented hH hc hd ha hb he.symm h (by omega))


def fits (X : ℕ) (S : Shift) : Prop := 2*S.1 ≤ X ∧ 2*S.2.1 ≤ X ∧ 2*S.2.2 ≤ X

def offst (S : Shift) (X u v : ℕ) : Ix → ℤ :=
  ![2*(S.2.1:ℤ)*u, -2*(S.2.2:ℤ)*u, ((X:ℤ)-2*S.2.2)*u, -((X:ℤ)-2*S.2.1)*u,
    -2*(S.1:ℤ)*v, ((X:ℤ)-2*S.1)*v]

def levels (S : Shift) (X u v h : ℕ) (i : Ix) : ℤ :=
  sl u v i * h + offst S X u v i

def separate (S : Shift) (X u v h : ℕ) := Function.Injective (levels S X u v h)

set_option maxHeartbeats 2200000 in
lemma vectors {S : Shift} {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u) (i j : Ix)
    (h : sl u v i = sl u v j) (h' : offst S X u v i = offst S X u v j) : i = j := by
  have hx' : (16:ℤ) ≤ X := by exact_mod_cast hx
  have hv' : (0:ℤ) < v := by exact_mod_cast hv
  have hu' : (v:ℤ) < u := by exact_mod_cast hvu
  have hs : (v:ℤ)^2 < (u:ℤ)^2 := by nlinarith
  have hsp : 0 < (v:ℤ)^2 := by positivity
  have hxp : (0:ℤ) < (X:ℤ)*v := by positivity
  have hun : u ≠ 0 := by omega
  have hxn : X ≠ 0 := by omega
  have hxu : (0:ℤ) < (X:ℤ)*u := by exact mul_pos (by omega) (by omega)
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [sl,offst,hun,hxn] at h h' <;> linarith)

lemma bad_fibre {S : Shift} {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u)
    {i j : Ix} (hij : i ≠ j) {a b : ℕ}
    (ha : levels S X u v a i = levels S X u v a j)
    (hb : levels S X u v b i = levels S X u v b j) : a = b := by
  unfold levels at ha hb
  have he : (sl u v i - sl u v j) * ((a:ℤ) - b) = 0 := by
    linarith only [ha,hb]
  rcases mul_eq_zero.mp he with hf | hf
  · have hh := sub_eq_zero.mp hf
    rw [hh] at ha
    exact False.elim (hij (vectors (S:=S) hx hv hvu i j hh (add_left_cancel ha)))
  · exact_mod_cast sub_eq_zero.mp hf

lemma bad_count {S : Shift} {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u)
    (I : Finset ℕ) : (I.filter (fun h => ¬separate S X u v h)).card ≤ 36 := by
  let F := fun i j : Ix => I.filter fun h => i ≠ j ∧ levels S X u v h i = levels S X u v h j
  have hf (i j : Ix) : (F i j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,hne,he⟩ := mem_filter.mp ha
    exact bad_fibre (S:=S) hx hv hvu hne he (mem_filter.mp hb).2.2
  let T := fun i : Ix => univ.biUnion (F i)
  have ht (i : Ix) : (T i).card ≤ 6 := by
    have := card_biUnion_le_card_mul univ (F i) 1 (fun j _ => hf i j)
    simpa [T,Ix] using this
  have hsub : I.filter (fun h => ¬separate S X u v h) ⊆ univ.biUnion T := by
    intro h hh
    obtain ⟨hh,hne⟩ := mem_filter.mp hh
    unfold separate Function.Injective at hne
    push Not at hne
    obtain ⟨i,j,he,hij⟩ := hne
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_filter.mpr ⟨hh,hij,he⟩⟩⟩
  refine (card_le_card hsub).trans ?_
  simpa [Ix] using card_biUnion_le_card_mul univ T 6 (fun i _ => ht i)

set_option maxHeartbeats 700000 in
lemma level_bound {S : Shift} {X u v h : ℕ} (hx : 16 ≤ X) (hf : fits X S) (hb : ProbeSieve.ValidBase X u v h)
    (i : Ix) : |levels S X u v h i| ≤ 2*(X:ℤ)*u := by
  obtain ⟨hv,hvu,hs,hh,hhu⟩ := hb
  have h₁ : (16:ℤ) ≤ X := by exact_mod_cast hx
  have h₂ : (0:ℤ) < v := by exact_mod_cast hv
  have h₃ : (v:ℤ) < u := by exact_mod_cast hvu
  have h₄ : (0:ℤ) < h := by exact_mod_cast hh
  have h₅ : (h:ℤ)*u < X := by exact_mod_cast hhu
  have h₆ : (0:ℤ) < u := h₂.trans h₃
  have ha : 2*(S.1:ℤ)*v ≤ (X:ℤ)*v :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf.1) h₂.le
  have hb' : 2*(S.2.1:ℤ)*u ≤ (X:ℤ)*u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf.2.1) h₆.le
  have hd : 2*(S.2.2:ℤ)*u ≤ (X:ℤ)*u :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hf.2.2) h₆.le
  have hza : 0 ≤ (S.1:ℤ)*v := by positivity
  have hzb : 0 ≤ (S.2.1:ℤ)*u := by positivity
  have hzd : 0 ≤ (S.2.2:ℤ)*u := by positivity
  have hxv : (X:ℤ)*v ≤ (X:ℤ)*u := mul_le_mul_of_nonneg_left h₃.le (by omega)
  have hlt : (v:ℤ)^2 ≤ (u:ℤ)^2 := by nlinarith
  have hsv := mul_le_mul_of_nonneg_right hlt h₄.le
  have hsu := mul_le_mul_of_nonneg_right h₅.le h₆.le
  have hp : 0 ≤ (v:ℤ)^2*h := by positivity
  fin_cases i <;> simp [levels,sl,offst,abs_le] <;>
    constructor <;> linarith

lemma excluded_bounds {S : Shift} {X u v h : ℕ} (hx : 16 ≤ X) (hf : fits X S) (hb : ProbeSieve.ValidBase X u v h)
    (hi : separate S X u v h) :
    0 < excluded u v (levels S X u v h) ∧ excluded u v (levels S X u v h) ≤ X^100 := by
  have hb' := hb
  obtain ⟨hv,hvu,hs,hh,hhu⟩ := hb'
  have hu : 0 < u := hv.trans hvu
  have hull : 4*u ≤ X := by nlinarith [sq_nonneg ((u:ℤ)-4)]
  have hD (i j : Ix) : delta (levels S X u v h) i j ≤ X^2 := by
    unfold delta
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · have hh₁ := abs_le.mp (level_bound hx hf hb i)
      have hh₂ := abs_le.mp (level_bound hx hf hb j)
      have hu' : 4*(u:ℤ) ≤ X := by exact_mod_cast hull
      have hq := mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg X)
      have hq' : (4:ℤ)*X*u ≤ (X:ℤ)^2 := by linarith
      have hh' : |levels S X u v h i-levels S X u v h j| ≤ (X:ℤ)^2 := by
        rw [abs_le]; constructor <;> linarith
      rw [← Int.natCast_natAbs] at hh'
      exact_mod_cast hh'
  unfold excluded
  constructor
  · refine Nat.mul_pos (by positivity) (prod_pos fun i _ => prod_pos fun j _ => ?_)
    unfold delta
    split
    · exact Nat.one_pos
    next hne =>
      exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun he => hne (hi he)))
  · calc
      _ ≤ X^3 * ∏ _i : Ix, ∏ _j : Ix, X^2 := by
        apply Nat.mul_le_mul
        · rw [pow_succ, sq]
          exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        · exact Finset.prod_le_prod (fun i _ => Finset.prod_le_prod (fun j _ => hD i j))
      _ = X^75 := by simp [Ix,← pow_mul,← pow_add]
      _ ≤ X^100 := Nat.pow_le_pow_right (by omega) (by decide)

lemma gates {S : Shift} {N u v h g : ℕ} (hg : rayOK S N u v h g) :
    viable u v g (levels S (2*N) u v h) := by
  obtain ⟨a,b,d,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hd,hd'⟩,e₁,e₂,e₃⟩ := hg
  have haN : a+S.1 ≤ N := by have := ha'.pos; omega
  have hbN : b+S.2.1 ≤ N := by have := hb'.pos; omega
  have hdN : d+S.2.2 ≤ N := by have := hd'.pos; omega
  have A : 2*(a:ℤ) = (h:ℤ)*v+(g:ℤ)*u := by exact_mod_cast e₁
  have B : 2*(b:ℤ)+(g:ℤ)*v = (h:ℤ)*u := by exact_mod_cast e₂
  have D : 2*(d:ℤ) = (h:ℤ)*u+(g:ℤ)*v := by exact_mod_cast e₃
  have ah := congrArg (fun z : ℤ => z*v) A
  have bh := congrArg (fun z : ℤ => z*u) B
  have dh := congrArg (fun z : ℤ => z*u) D
  intro i
  fin_cases i
  · refine ⟨b+S.2.1,hb,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [bh]
  · refine ⟨d+S.2.2,hd,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [dh]
  · refine ⟨N-(d+S.2.2),hd',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub hdN]
    linarith only [dh]
  · refine ⟨N-(b+S.2.1),hb',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub hbN]
    linarith only [bh]
  · refine ⟨a+S.1,ha,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [ah]
  · refine ⟨N-(a+S.1),ha',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub haN]
    linarith only [ah]

def rays (S : Shift) (N u v h : ℕ) : Finset ℕ :=
  (range (ProbeSieve.Width (2*N) u)).filter fun g => rayOK S N u v h g

lemma sift_rays {S : Shift} {N u v h : ℕ} (hu : 0 < u) (hv : 0 < v) :
    let X := 2*N
    let T := levels S X u v h
    ((rays S N u v h).card:ℝ) ≤
      (ProbeSieve.sift (ProbeSieve.Width X u) (ProbeSieve.ps X (excluded u v T))
        (forbidden u v T)).card + 12 * ProbeSieve.cut X := by
  intro X T
  let P := ProbeSieve.ps X (excluded u v T)
  let R := forbidden u v T
  let sft := ProbeSieve.sift (ProbeSieve.Width X u) P R
  have sub : rays S N u v h ⊆ sft ∪ exceptions X u v T := by
    intro g hg
    obtain ⟨hg,hr⟩ := mem_filter.mp hg
    by_cases hn : ∀ p ∈ P, ¬ProbeSieve.hit R p g
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,hn⟩)
    push Not at hn
    obtain ⟨p,hp,hz⟩ := hn
    exact mem_union_right _ (exception_of_hit hu hv (gates hr) hp hz)
  have hh : (rays S N u v h).card ≤ sft.card + 6*⌊ProbeSieve.cut X⌋₊ :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (exceptions_bound X u v T) _))
  have hhr : ((rays S N u v h).card:ℝ) ≤ sft.card + 6*(⌊ProbeSieve.cut X⌋₊:ℝ) := by
    exact_mod_cast hh
  have hp : 0 ≤ ProbeSieve.cut X := (Real.exp_pos _).le
  change ((rays S N u v h).card:ℝ) ≤ sft.card + 12 * ProbeSieve.cut X
  linarith only [hhr,Nat.floor_le hp,hp]


def cell (S : Shift) (N u v h : ℕ) : Finset Quad :=
  (rays S N u v h).biUnion fun g => orbit (canon u v h g)

def band (S : Shift) (N u v : ℕ) := (Hset (2*N) u v).biUnion (cell S N u v)
def cone (S : Shift) (N u : ℕ) := (Vset u).biUnion (band S N u)
def cloud (S : Shift) (N : ℕ) := (Uset (2*N)).biUnion (cone S N)

lemma le_cover {N H : ℕ} (hH : H ≤ N) :
    proper (squares (coords N H)) ⊆ (choices N H).biUnion (fun S => cloud S N) := by
  intro q hq
  obtain ⟨u,v,h,g,hv,hvu,hs,hh,hhu,hgu,hr,hm⟩ := all_captured hH hq
  obtain ⟨S,hS,hr⟩ := hr
  refine mem_biUnion.mpr ⟨S,hS,?_⟩
  have hu : 0 < u := hv.trans hvu
  have wh : h < ProbeSieve.Width (2*N) u :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr hhu.le)
  have wg : g < ProbeSieve.Width (2*N) u :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr hgu.le)
  refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by rwa [← sq])⟩,?_⟩
  refine mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨hv,by omega⟩,?_⟩
  refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr wh,hv,hvu,hs,hh,hhu⟩,?_⟩
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr wg,hr⟩,hm⟩

lemma cell_bound (S : Shift) (N u v h : ℕ) : (cell S N u v h).card ≤ (rays S N u v h).card*4 := by
  refine card_biUnion_le_card_mul _ _ 4 (fun g _ => ?_)
  unfold orbit
  iterate 3
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_singleton _).le

lemma split_band {S : Shift} {N u v : ℕ} (hX : 16 ≤ 2*N) (hv : 0 < v) (hvu : v < u)
    (hL : 1 ≤ Real.log ((2*N:ℕ):ℝ))
    (hw : Real.log ((2*N:ℕ):ℝ)^6 ≤ (ProbeSieve.Width (2*N) u:ℝ))
    (hr : ∀ h ∈ Hset (2*N) u v, separate S (2*N) u v h →
      ((rays S N u v h).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
        (ProbeSieve.Width (2*N) u:ℝ) * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ)) :
    ((band S N u v).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
      148 * (ProbeSieve.Width (2*N) u:ℝ)^2 * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  let X := 2*N
  let W := ProbeSieve.Width X u
  let L := Real.log (X:ℝ)
  let J := L^(1/4:ℝ)
  let H := Hset X u v
  let P := H.filter (separate S X u v)
  let Q := H.filter (fun h => ¬separate S X u v h)
  have hL' : 1 ≤ L := hL
  have hJ : 1 ≤ J := Real.one_le_rpow hL' (by norm_num)
  have hJ' : 0 ≤ J := zero_le_one.trans hJ
  have hx : 0 ≤ L^6 := by positivity
  have hp : P.card ≤ W :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
  have hq : Q.card ≤ 36 := bad_count (S:=S) hX hv hvu H
  have hC (h : ℕ) : ((cell S N u v h).card:ℝ) ≤ (rays S N u v h).card*4 := by
    exact_mod_cast cell_bound S N u v h
  have hgood : ((P.biUnion (cell S N u v)).card:ℝ)*L^6 ≤ W*(4*(W:ℝ)*J) := by
    refine uniform_aggregate P _ hx (by positivity) hp ?_
    intro h hh
    obtain ⟨hh,hsep⟩ := mem_filter.mp hh
    have ht : ((rays S N u v h).card:ℝ)*L^6 ≤ W*J := hr h hh hsep
    linarith only [ht,mul_le_mul_of_nonneg_right (hC h) hx]
  have hbad : ((Q.biUnion (cell S N u v)).card:ℝ)*L^6 ≤ ((36:ℕ):ℝ)*(4*(W:ℝ)^2*J) := by
    refine uniform_aggregate Q _ hx (by positivity) hq ?_
    intro h _
    have hr' : (rays S N u v h).card ≤ W := (card_filter_le _ _).trans_eq (card_range _)
    have hct : ((cell S N u v h).card:ℝ) ≤ W*(4:ℝ) :=
      (hC h).trans (by exact_mod_cast Nat.mul_le_mul_right 4 hr')
    calc
      _ ≤ ((W:ℝ)*4)*W := mul_le_mul hct hw hx (by positivity)
      _ = 4*(W:ℝ)^2 := by ring
      _ ≤ 4*(W:ℝ)^2*J := le_mul_of_one_le_right (by positivity) hJ
  have hsub : band S N u v ⊆ (P.biUnion (cell S N u v)) ∪ (Q.biUnion (cell S N u v)) := by
    intro q hq'
    obtain ⟨h,hh,hc⟩ := mem_biUnion.mp hq'
    by_cases hs : separate S X u v h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,hs⟩,hc⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,hs⟩,hc⟩)
  have hub : ((band S N u v).card:ℝ) ≤
      (P.biUnion (cell S N u v)).card + ((Q.biUnion (cell S N u v)).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change ((band S N u v).card:ℝ)*L^6 ≤ 148*(W:ℝ)^2*J
  norm_num only [Nat.cast_ofNat] at hbad
  linarith only [hgood,hbad,mul_le_mul_of_nonneg_right hub hx]

lemma uniform_band :
    ∀ᶠ N : ℕ in atTop, ∀ S : Shift, fits (2*N) S → ∀ u ∈ Uset (2*N), ∀ v ∈ Vset u,
      ((band S N u v).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
        148 * (ProbeSieve.Width (2*N) u:ℝ)^2 * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  have hup := ProbeSieve.upper
  unfold ProbeSieve.Upper at hup
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend_double.eventually hup,tend_double.eventually ProbeSieve.scale,
    tend_double.eventually (eventually_ge_atTop 16),
    tend_double.eventually (ht.eventually (eventually_ge_atTop 1))] with N hu hsc hx hl
  intro S hf u hu' v hv'
  obtain ⟨hu₂,hur⟩ := mem_Icc.mp hu'
  obtain ⟨hv,hvu⟩ := mem_Icc.mp hv'
  have hs : u^2 ≤ 2*N := by rw [sq]; exact Nat.le_sqrt.mp hur
  have hbase : ProbeSieve.ValidBase (2*N) u v 1 :=
    ⟨hv, by omega, hs, Nat.one_pos, by rw [one_mul]; nlinarith⟩
  have hw := ProbeSieve.width_bounds hbase
  have hscale : Real.log ((2*N:ℕ):ℝ)^6 ≤ (ProbeSieve.Width (2*N) u:ℝ) := by
    refine le_trans ?_ (hsc.2.2 _ hw.1)
    apply le_mul_of_one_le_left (by positivity)
    have h₀ : 0 ≤ ProbeSieve.cut (2*N) := zero_le_one.trans hsc.1
    linarith only [hsc.1,pow_nonneg h₀ (2*ProbeSieve.depth (2*N))]
  refine split_band (S:=S) hx hv (by omega) hl hscale ?_
  intro h hh hsep
  have hb := (mem_filter.mp hh).2
  obtain ⟨hd,hd'⟩ := excluded_bounds hx hf hb hsep
  exact hu _ _ 6 _ _ hw.1 hw.2 hd hd' (by decide) (by decide)
    (valid_forbidden (2*N) u v (levels S (2*N) u v h)) (sift_rays (S:=S) (by omega) hv)

theorem cloud_bound :
    ∀ᶠ N : ℕ in atTop, ∀ S : Shift, fits (2*N) S →
      ((cloud S N).card:ℝ)*Real.log ((2*N:ℕ):ℝ)^6 ≤
        1480 * ((2*N:ℕ):ℝ)^2 * Real.log ((2*N:ℕ):ℝ) * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  filter_upwards [uniform_band,logarithm.eventually (eventually_ge_atTop 1)]
    with N hN hL
  intro S hf
  let X := 2*N
  let L := Real.log (X:ℝ)
  let J := L^(1/4:ℝ)
  have hl : 1 ≤ L := hL
  have hx : 0 ≤ L^6 := by positivity
  have hJ : 0 ≤ J := Real.rpow_nonneg (zero_le_one.trans hl) _
  have hcone (u : ℕ) (hu : u ∈ Uset X) : ((cone S N u).card:ℝ)*L^6 ≤
      (u:ℝ) * (148*(ProbeSieve.Width X u:ℝ)^2*J) := by
    refine uniform_aggregate (Vset u) (band S N u) hx (by positivity) ?_ (hN S hf u hu)
    unfold Vset
    rw [Nat.card_Icc]
    omega
  have hsum := aggregate (Uset X) (cone S N) hx
    (fun u => (u:ℝ) * (148*(ProbeSieve.Width X u:ℝ)^2*J)) hcone
  have hwidth : (∑ u ∈ Uset X, (u:ℝ)*(ProbeSieve.Width X u:ℝ)^2) ≤
      10*(X:ℝ)^2*L := ProbeSieve.width_sum X hl
  refine hsum.trans ?_
  change _ ≤ 1480*(X:ℝ)^2*L*J
  calc
    _ = 148*(∑ u ∈ Uset X, (u:ℝ)*(ProbeSieve.Width X u:ℝ)^2)*J := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ 148*(10*(X:ℝ)^2*L)*J := by gcongr
    _ = _ := by ring


theorem collision_bound :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, H ≤ N →
      (((proper (squares (coords N H))).card):ℝ)*Real.log ((2*N:ℕ):ℝ)^6 ≤
        11840 * ((2*N:ℕ):ℝ)^2 * Real.log ((2*N:ℕ):ℝ) * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  filter_upwards [cloud_bound,logarithm.eventually (eventually_ge_atTop 1)]
    with N hN hL
  intro H hH
  let L := Real.log ((2*N:ℕ):ℝ)
  have hl : 1 ≤ L := hL
  have hl' : 0 ≤ L := zero_le_one.trans hl
  have hS : (choices N H).card ≤ 8 := by
    have h : (offsets N H).card ≤ 2 := by
      unfold offsets
      exact (card_insert_le _ _).trans (by simp)
    rw [choices,card_product,card_product]
    exact Nat.mul_le_mul h (Nat.mul_le_mul h h)
  have hsub : ((proper (squares (coords N H))).card:ℝ) ≤
      ((choices N H).biUnion (fun S => cloud S N)).card := by
    exact_mod_cast card_le_card (le_cover hH)
  have hfit (S : Shift) (hs : S ∈ choices N H) : fits (2*N) S := by
    simp only [choices,offsets,mem_product,mem_insert,mem_singleton] at hs
    unfold fits
    omega
  have hj : 0 ≤ L^(1/4:ℝ) := Real.rpow_nonneg hl' _
  have hx : 0 ≤ L^6 := by positivity
  have hcost : 0 ≤ 1480*((2*N:ℕ):ℝ)^2*L*L^(1/4:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_right hsub hx).trans ?_
  have hc : (((choices N H).biUnion (fun S => cloud S N)).card:ℝ) ≤
      ∑ S ∈ choices N H, ((cloud S N).card:ℝ) := by exact_mod_cast card_biUnion_le
  have hd (S : Shift) (hs : S ∈ choices N H) : ((cloud S N).card:ℝ)*L^6 ≤
      1480*((2*N:ℕ):ℝ)^2*L*L^(1/4:ℝ) := hN S (hfit S hs)
  refine (mul_le_mul_of_nonneg_right hc hx).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hd).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS) hcost).trans_eq ?_
  change ((8:ℕ):ℝ) * _ = 11840 * ((2*N:ℕ):ℝ)^2 * L * L^(1/4:ℝ)
  push_cast
  ring

end
end RadiusShift

#print axioms RadiusShift.collision_bound
