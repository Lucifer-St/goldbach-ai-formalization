import Mathlib
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.FibreSix
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.WidthSum

/-
Predecessor-circle spectrum: a conditional density theorem and a small case.
The target with no density hypothesis remains open in this file.
A direction count adapted from gfhdhytghd, proof f559beaba89ac2b55b0b36bbe8bd60060c76fe7d
in CGandGameEngineLearner/goldbach-proofs, Apache 2.0. The factor_edges
and aggregate lemmas adapt Normalize and SumRays; the six shifted
forms, affine separation and exceptional-fibre accounting here are different.
-/

open Finset
open scoped Pointwise
namespace PredecessorRadii

def reps (N : ℕ) : Finset ℕ :=
  (Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime

def prev (N : ℕ) : Finset ℕ := (reps N).image (fun x => x-1)

def squares (A : Finset ℕ) : Finset ℕ := A.image (fun x => x^2)

def radii (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun v => v.1^2 + v.2^2

lemma prev_card (N : ℕ) : (prev N).card = (reps N).card := by
  apply card_image_of_injOn
  intro x hx y hy heq
  obtain ⟨hx₁, _⟩ := mem_Icc.mp (mem_filter.mp hx).1
  obtain ⟨hy₁, _⟩ := mem_Icc.mp (mem_filter.mp hy).1
  change x - 1 = y - 1 at heq
  omega

lemma prev_symm (N : ℕ) : ∀ x ∈ prev N, x ≤ N-2 ∧ (N-2)-x ∈ prev N := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp, hp₁, hp₂⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hp
  refine ⟨by omega, mem_image.mpr ⟨N-p, ?_, by omega⟩⟩
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hp₂, ?_⟩
  rwa [show N-(N-p) = p by omega]

lemma squares_card (A : Finset ℕ) : (squares A).card = A.card := by
  exact card_image_of_injective _ (Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0))

lemma in_radii {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) :
    x^2 + y^2 ∈ radii A :=
  mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩,rfl⟩

lemma sum_squares (A : Finset ℕ) : squares A + squares A = radii A := by
  ext t
  constructor
  · intro ht
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact in_radii hx hy
  · intro ht
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_add.mpr ⟨x^2,mem_image.mpr ⟨x,hx,rfl⟩,y^2,mem_image.mpr ⟨y,hy,rfl⟩,rfl⟩

def pairs (B : Finset ℕ) := B ×ˢ B

def collisions (B : Finset ℕ) :=
  (pairs B ×ˢ pairs B).filter fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2

def proper (B : Finset ℕ) :=
  (collisions B).filter fun p => p.2 ≠ p.1 ∧ p.2 ≠ p.1.swap

lemma diagonal_budget (B : Finset ℕ) :
    B.addEnergy B + B.card ≤ (proper B).card + 2 * B.card^2 := by
  let d := (pairs B).image (fun p => (p,p))
  let s := (pairs B).image (fun p => (p,p.swap))
  let z := B.image (fun p => ((p,p),(p,p)))
  have hd : d.card = B.card^2 := by
    have hi : Function.Injective (fun p : ℕ × ℕ => (p,p)) :=
      fun _ _ h => congrArg Prod.fst h
    unfold d pairs
    rw [card_image_of_injective _ hi,card_product,sq]
  have hs : s.card = B.card^2 := by
    have hi : Function.Injective (fun p : ℕ × ℕ => (p,p.swap)) :=
      fun _ _ h => congrArg Prod.fst h
    unfold s pairs
    rw [card_image_of_injective _ hi,card_product,sq]
  have hz : z.card = B.card := by
    exact card_image_of_injective _ (fun _ _ h => congrArg (fun p => p.1.1) h)
  have hz' : z ⊆ d ∩ s := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have hh : (x,x) ∈ pairs B := mem_product.mpr ⟨hx,hx⟩
    exact mem_inter.mpr ⟨mem_image.mpr ⟨(x,x),hh,rfl⟩,mem_image.mpr ⟨(x,x),hh,rfl⟩⟩
  have hmain : collisions B ⊆ proper B ∪ (d ∪ s) := by
    intro p hp
    have hmem : p.1 ∈ pairs B := (mem_product.mp (mem_filter.mp hp).1).1
    by_cases h : p.2 = p.1
    · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p.1,hmem,Prod.ext rfl h.symm⟩))
    by_cases h' : p.2 = p.1.swap
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨p.1,hmem,Prod.ext rfl h'.symm⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,h,h'⟩)
  have hh := (card_le_card hmain).trans (card_union_le _ _)
  have hz'' := card_le_card hz'
  have hu := card_union_add_card_inter d s
  rw [addEnergy_eq_card_filter]
  change (collisions B).card + B.card ≤ _
  omega

lemma sufficient (A : Finset ℕ)
    (h : (proper (squares A)).card ≤ A.card^2 + A.card) :
    A.card^2 ≤ 3 * (radii A).card := by
  have he := diagonal_budget (squares A)
  rw [squares_card] at he
  have hE : (squares A).addEnergy (squares A) ≤ 3*A.card^2 := by omega
  have he' := le_card_add_mul_addEnergy (squares A) (squares A)
  rw [squares_card,sum_squares] at he'
  by_cases hz : A.card = 0
  · simp [hz]
  have hp : 0 < A.card^2 := Nat.pow_pos (by omega : 0 < A.card)
  apply Nat.le_of_mul_le_mul_right _ hp
  refine he'.trans ?_
  calc
    _ ≤ (radii A).card * (3*A.card^2) := Nat.mul_le_mul_left _ hE
    _ = 3*(radii A).card * A.card^2 := by ring

lemma goal_of_proper (N : ℕ)
    (h : (proper (squares (prev N))).card ≤ (reps N).card^2 + (reps N).card) :
    ((reps N).card:ℝ)^2 ≤ 3*((radii (prev N)).card:ℝ) := by
  have hc := sufficient (prev N) (by rw [prev_card]; exact h)
  rw [prev_card] at hc
  exact_mod_cast hc

lemma one_row (A : Finset ℕ) : A.card ≤ (radii A).card := by
  by_cases h : A.Nonempty
  · obtain ⟨a,ha⟩ := h
    let f : ℕ → ℕ := fun x => x^2 + a^2
    have hsub : A.image f ⊆ radii A := image_subset_iff.mpr (fun _ hx => in_radii hx ha)
    have hi : Function.Injective f := fun _ _ hxy =>
      (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (Nat.add_right_cancel hxy)
    rw [← card_image_of_injective A hi]
    exact card_le_card hsub
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma two_rows {A : Finset ℕ} {K : ℕ} (h3 : 3 ≤ A.card)
    (hs : ∀ x ∈ A, x ≤ K ∧ K-x ∈ A) : 2*A.card ≤ (radii A).card := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' hn
  have ha : a ∈ A := min'_mem A hn
  have amin : ∀ x ∈ A, a ≤ x := fun x hx => min'_le A x hx
  have hea := card_erase_add_one ha
  have hn' : (A.erase a).Nonempty := card_pos.mp (by omega)
  let b := (A.erase a).min' hn'
  have hb' : b ∈ A.erase a := min'_mem _ _
  obtain ⟨hba,hb⟩ := mem_erase.mp hb'
  have hab : a < b := lt_of_le_of_ne (amin b hb) (Ne.symm hba)
  have bmin : ∀ x ∈ A.erase a, b ≤ x := fun x hx => min'_le _ x hx
  have heb := card_erase_add_one hb'
  have hn'' : ((A.erase a).erase b).Nonempty := card_pos.mp (by omega)
  obtain ⟨c,hc⟩ := hn''
  obtain ⟨hcb,hc'⟩ := mem_erase.mp hc
  have hbc : b < c := lt_of_le_of_ne (bmin c hc') (Ne.symm hcb)
  have hcA := (mem_erase.mp hc').2
  have hca := amin _ (hs c hcA).2
  have hcK := (hs c hcA).1
  have hsum : a+b < K := by omega
  let z := K-a
  let y := K-b
  have hz : z ∈ A := (hs a ha).2
  have hy : y ∈ A := (hs b hb).2
  have hbalance : b^2 + y^2 < a^2 + z^2 := by
    have hy' : y+b=K := by unfold y; omega
    have hz' : z+a=K := by unfold z; omega
    have hp := Nat.mul_pos (show 0 < b-a by omega) (show 0 < K-(a+b) by omega)
    have heq : b^2 + y^2 + 2*((b-a)*(K-(a+b))) = a^2 + z^2 := by
      have hk : K = (K-(a+b)) + (a+b) := by omega
      have hd : b = (b-a) + a := by omega
      have hy'' : y = (K-(a+b)) + a := by omega
      have hz'' : z = (K-(a+b)) + ((b-a)+a) := by omega
      rw [hy'',hz'']
      nth_rw 1 [hd]
      ring
    omega
  let lo : ℕ → ℕ := fun x => a^2 + x^2
  let hi : ℕ → ℕ := fun x => x^2 + z^2
  have hilo : Function.Injective lo := fun _ _ h =>
    (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (Nat.add_left_cancel h)
  have hihi : Function.Injective hi := fun _ _ h =>
    (Nat.pow_left_inj (by decide : (2:ℕ) ≠ 0)).mp (Nat.add_right_cancel h)
  let U := A.image lo
  let V := (A.erase a).image hi
  have hu : ∀ u ∈ U, u ≤ a^2 + z^2 := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have hxa := amin _ (hs x hx).2
    have hxK := (hs x hx).1
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (by unfold z; omega : x ≤ z) 2) _
  have hv : ∀ u ∈ V, a^2 + z^2 < u := by
    intro u hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    have hax : a < x := lt_of_lt_of_le hab (bmin x hx)
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_left hax (by decide : (2:ℕ) ≠ 0)) _
  have hdis : Disjoint U V :=
    disjoint_left.mpr (fun u hu' hv' => not_lt_of_ge (hu u hu') (hv u hv'))
  have hout : b^2 + y^2 ∉ U ∪ V := by
    intro he
    rcases mem_union.mp he with he | he
    · obtain ⟨x,hx,hx'⟩ := mem_image.mp he
      change a^2+x^2 = _ at hx'
      by_cases hxz : x=z
      · rw [hxz] at hx'; omega
      have hr : K-x ∈ A.erase a := mem_erase.mpr
        ⟨by have := (hs x hx).1; unfold z at hxz; omega, (hs x hx).2⟩
      have hb' := bmin _ hr
      have hxy : x ≤ y := by have := (hs x hx).1; unfold y; omega
      have hxy' := Nat.pow_le_pow_left hxy 2
      have hab' := Nat.pow_lt_pow_left hab (by decide : (2:ℕ) ≠ 0)
      omega
    · exact (lt_asymm hbalance) (hv _ he)
  have hsub : insert (b^2+y^2) (U ∪ V) ⊆ radii A := by
    refine insert_subset (in_radii hb hy) (union_subset ?_ ?_)
    · exact image_subset_iff.mpr (fun _ hx => in_radii ha hx)
    · exact image_subset_iff.mpr (fun _ hx => in_radii (mem_erase.mp hx).2 hz)
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hout,card_union_of_disjoint hdis] at hcard
  have hu' : U.card = A.card := card_image_of_injective _ hilo
  have hv' : V.card = (A.erase a).card := card_image_of_injective _ hihi
  omega

lemma small (N : ℕ) (h : (reps N).card ≤ 6) :
    ((reps N).card:ℝ)^2 ≤ 3*((radii (prev N)).card:ℝ) := by
  rw [← prev_card N] at h ⊢
  suffices (prev N).card^2 ≤ 3*(radii (prev N)).card by exact_mod_cast this
  by_cases h3 : 3 ≤ (prev N).card
  · have hh := two_rows h3 (prev_symm N)
    nlinarith
  · have hh := one_row (prev N)
    nlinarith

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def shell (a b c d : ℕ) : Quad := ((a^2,b^2),(c^2,d^2))

def orbit (q : Quad) : Finset Quad :=
  {q, q.swap, (q.2.swap,q.1.swap), (q.1.swap,q.2.swap)}

def gap (x y : ℕ) := (x-y)+(y-x)

def canon (u v h g : ℕ) : Quad :=
  shell ((h*v+g*u)/2) ((h*u-g*v)/2) (gap (h*v) (g*u) / 2) ((h*u+g*v)/2)

def eligible (N x : ℕ) : Prop := (x+1).Prime ∧ (N-(x+1)).Prime

lemma data_of_prev {N x : ℕ} (hx : x ∈ prev N) :
    0 < x ∧ x < N ∧ eligible N x := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hp, hp₁, hp₂⟩ := mem_filter.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hp
  have := hp₁.two_le
  refine ⟨by omega,by omega,?_⟩
  unfold eligible
  rw [Nat.sub_add_cancel hlo]
  exact ⟨hp₁,hp₂⟩

def rayOK (N u v h g : ℕ) : Prop :=
  ∃ a b d : ℕ, eligible N a ∧ eligible N b ∧ eligible N d ∧
    2*a = h*v+g*u ∧ 2*b+g*v = h*u ∧ 2*d = h*u+g*v

def captured (N : ℕ) (q : Quad) : Prop :=
  ∃ u v h g : ℕ, 0 < v ∧ v < u ∧ u^2 ≤ 2*N ∧ 0 < h ∧ h*u < 2*N ∧
    g*u < 2*N ∧ rayOK N u v h g ∧ q ∈ orbit (canon u v h g)

lemma swap_rows {N a b c d : ℕ} (h : captured N (shell c d a b)) :
    captured N (shell a b c d) := by
  obtain ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hq⟩ := h
  refine ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  generalize canon u v h g = q at hq ⊢
  have hh : shell a b c d = (shell c d a b).swap := rfl
  rw [hh]
  simp only [orbit,mem_insert,mem_singleton] at hq ⊢
  rcases hq with hq | hq | hq | hq <;> rw [hq] <;> simp

lemma swap_both {N a b c d : ℕ} (h : captured N (shell d c b a)) :
    captured N (shell a b c d) := by
  obtain ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,hq⟩ := h
  refine ⟨u,v,h,g,h₁,h₂,h₃,h₄,h₅,h₆,h₇,?_⟩
  generalize canon u v h g = q at hq ⊢
  have hh : shell a b c d = ((shell d c b a).2.swap,(shell d c b a).1.swap) := rfl
  rw [hh]
  simp only [orbit,mem_insert,mem_singleton] at hq ⊢
  rcases hq with hq | hq | hq | hq <;> rw [hq] <;> simp
  exact Or.inr (Or.inl rfl)

lemma factor_edges {A B C D : ℕ} (hA : 0 < A) (he : A*B = C*D) :
    ∃ u v g h : ℕ, A = g*u ∧ B = h*v ∧ C = g*v ∧ D = h*u := by
  obtain ⟨u,v,hcop,h₁,h₂⟩ := Nat.exists_coprime A C
  let g := A.gcd C
  have hg : 0 < g := Nat.gcd_pos_of_pos_left C hA
  have e₁ : A = g*u := h₁.trans (mul_comm _ _)
  have e₂ : C = g*v := h₂.trans (mul_comm _ _)
  have hu : 0 < u := Nat.pos_of_mul_pos_left (e₁ ▸ hA : 0 < g*u)
  have e : u*B = v*D := by
    apply Nat.mul_left_cancel hg
    rw [← mul_assoc, ← mul_assoc, ← e₁, ← e₂, he]
  obtain ⟨h,hh⟩ := hcop.dvd_of_dvd_mul_left (show u ∣ v*D by rw [← e]; exact dvd_mul_right _ _)
  refine ⟨u,v,g,h,e₁,?_,e₂,hh.trans (mul_comm _ _)⟩
  apply Nat.mul_left_cancel hu
  rw [e,hh]
  ac_rfl

lemma capture_frame {a b c d N u v h g : ℕ}
    (ha : eligible N a) (hb : eligible N b) (hd : eligible N d)
    (hv : 0 < v) (hvu : v < u) (hu : u^2 ≤ 2*N) (hh : 0 < h)
    (hhu : h*u < 2*N) (hgu : g*u < 2*N)
    (e₁ : h*v + g*u = 2*a) (e₂ : h*u = d+b)
    (e₃ : g*v = d-b) (hbd : b < d) (e₄ : gap (h*v) (g*u) = 2*c) :
    captured N (shell a b c d) := by
  refine ⟨u,v,h,g,hv,hvu,hu,hh,hhu,hgu,?_,?_⟩
  · exact ⟨a,b,d,ha,hb,hd,e₁.symm,by omega,by omega⟩
  · have he : shell a b c d = canon u v h g := by
      unfold canon
      rw [e₁,e₂,e₃,e₄]
      congr 1 <;> omega
    rw [he]
    exact mem_insert_self _ _

lemma factor_eq {a b c d : ℕ} (he : a^2+b^2=c^2+d^2)
    (hac : c < a) (hbd : b < d) : (a-c)*(a+c) = (d-b)*(d+b) := by
  have h₁ : a = (a-c)+c := by omega
  have h₂ : d = (d-b)+b := by omega
  have h₃ := he
  rw [h₁,h₂] at h₃
  rw [show a+c = a-c+c+c by omega,show d+b = d-b+b+b by omega]
  nlinarith only [h₃]

lemma capture_sorted {a b c d N : ℕ}
    (ha : a ∈ prev N) (hb : b ∈ prev N) (hc : c ∈ prev N) (hd : d ∈ prev N)
    (he : a^2+b^2=c^2+d^2) (hac : c < a) (hbd : b < d) (hsize : d-b < a-c) :
    captured N (shell a b c d) := by
  obtain ⟨hap,han,ha'⟩ := data_of_prev ha
  obtain ⟨hbp,hbn,hb'⟩ := data_of_prev hb
  obtain ⟨hcp,hcn,_⟩ := data_of_prev hc
  obtain ⟨hdp,hdn,hd'⟩ := data_of_prev hd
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

lemma capture_oriented {a b c d N : ℕ}
    (ha : a ∈ prev N) (hb : b ∈ prev N) (hc : c ∈ prev N) (hd : d ∈ prev N)
    (he : a^2+b^2=c^2+d^2) (hac : c < a) (hns : ¬ (b=c ∧ a=d)) :
    captured N (shell a b c d) := by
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
    exact capture_sorted hd hc hb ha (by omega) hbd hac h
  · exact capture_sorted ha hb hc hd he hac hbd h

lemma all_captured {N : ℕ} {q : Quad} (hq : q ∈ proper (squares (prev N))) :
    captured N q := by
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
  · exact capture_oriented ha hb hc hd he h hn
  · exact swap_rows (capture_oriented hc hd ha hb he.symm h (by omega))

noncomputable section
open Filter
open scoped Classical

abbrev Ix := Fin 6

def sl (u v : ℕ) : Ix → ℤ :=
  ![(u:ℤ)^2, -(u:ℤ)^2, -(u:ℤ)^2, (u:ℤ)^2, -(v:ℤ)^2, -(v:ℤ)^2]

def offst (X u v : ℕ) : Ix → ℤ :=
  ![2*(u:ℤ), -2*(u:ℤ), ((X:ℤ)-2)*u, -((X:ℤ)-2)*u, -2*(v:ℤ), ((X:ℤ)-2)*v]

def levels (X u v h : ℕ) (i : Ix) : ℤ := sl u v i * h + offst X u v i

def coeff (u v : ℕ) : Ix → ℤ :=
  ![-2*(u:ℤ), 2*(u:ℤ), -2*(u:ℤ), 2*(u:ℤ), 2*(v:ℤ), -2*(v:ℤ)]

def separate (X u v h : ℕ) := Function.Injective (levels X u v h)

set_option maxHeartbeats 1500000 in
lemma vectors {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u) (i j : Ix)
    (h : sl u v i = sl u v j) (h' : offst X u v i = offst X u v j) : i = j := by
  have hx' : (16:ℤ) ≤ X := by exact_mod_cast hx
  have hv' : (0:ℤ) < v := by exact_mod_cast hv
  have hu' : (v:ℤ) < u := by exact_mod_cast hvu
  have hs : (v:ℤ)^2 < (u:ℤ)^2 := by nlinarith
  have hsp : 0 < (v:ℤ)^2 := by positivity
  have hxp : (0:ℤ) < (X:ℤ)*v := by positivity
  have hun : u ≠ 0 := by omega
  have hvn : v ≠ 0 := by omega
  have hxn : X ≠ 0 := by omega
  have hxu : (0:ℤ) < (X:ℤ)*u := by exact mul_pos (by omega) (by omega)
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [sl,offst,hun,hvn,hxn] at h h' <;> linarith)

lemma bad_fibre {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u)
    {i j : Ix} (hij : i ≠ j) {a b : ℕ}
    (ha : levels X u v a i = levels X u v a j)
    (hb : levels X u v b i = levels X u v b j) : a = b := by
  unfold levels at ha hb
  have he : (sl u v i - sl u v j) * ((a:ℤ) - b) = 0 := by
    linarith only [ha,hb]
  rcases mul_eq_zero.mp he with hf | hf
  · have hh := sub_eq_zero.mp hf
    rw [hh] at ha
    exact False.elim (hij (vectors hx hv hvu i j hh (add_left_cancel ha)))
  · exact_mod_cast sub_eq_zero.mp hf

lemma bad_count {X u v : ℕ} (hx : 16 ≤ X) (hv : 0 < v) (hvu : v < u)
    (I : Finset ℕ) : (I.filter (fun h => ¬separate X u v h)).card ≤ 36 := by
  let F := fun i j : Ix => I.filter fun h => i ≠ j ∧ levels X u v h i = levels X u v h j
  have hf (i j : Ix) : (F i j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨_,hne,he⟩ := mem_filter.mp ha
    exact bad_fibre hx hv hvu hne he (mem_filter.mp hb).2.2
  let T := fun i : Ix => univ.biUnion (F i)
  have ht (i : Ix) : (T i).card ≤ 6 := by
    have := card_biUnion_le_card_mul univ (F i) 1 (fun j _ => hf i j)
    simpa [T,Ix] using this
  have hsub : I.filter (fun h => ¬separate X u v h) ⊆ univ.biUnion T := by
    intro h hh
    obtain ⟨hh,hne⟩ := mem_filter.mp hh
    unfold separate Function.Injective at hne
    push Not at hne
    obtain ⟨i,j,he,hij⟩ := hne
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,
      mem_filter.mpr ⟨hh,hij,he⟩⟩⟩
  refine (card_le_card hsub).trans ?_
  simpa [Ix] using card_biUnion_le_card_mul univ T 6 (fun i _ => ht i)

lemma level_bound {X u v h : ℕ} (hx : 16 ≤ X) (hb : ProbeSieve.ValidBase X u v h)
    (i : Ix) : |levels X u v h i| ≤ 2*(X:ℤ)*u := by
  obtain ⟨hv,hvu,hs,hh,hhu⟩ := hb
  have h₁ : (16:ℤ) ≤ X := by exact_mod_cast hx
  have h₂ : (0:ℤ) < v := by exact_mod_cast hv
  have h₃ : (v:ℤ) < u := by exact_mod_cast hvu
  have h₄ : (0:ℤ) < h := by exact_mod_cast hh
  have h₅ : (h:ℤ)*u < X := by exact_mod_cast hhu
  have h₆ : (0:ℤ) < u := h₂.trans h₃
  have h2v : 2*(v:ℤ) ≤ (X:ℤ)*v := mul_le_mul_of_nonneg_right (by omega) h₂.le
  have hxv : (X:ℤ)*v ≤ (X:ℤ)*u := mul_le_mul_of_nonneg_left h₃.le (by omega)
  have hxx : 2*(u:ℤ) ≤ (X:ℤ)*u := mul_le_mul_of_nonneg_right (by omega) h₆.le
  have hlt : (v:ℤ)^2 ≤ (u:ℤ)^2 := by nlinarith
  have hsv := mul_le_mul_of_nonneg_right hlt h₄.le
  have hsu := mul_le_mul_of_nonneg_right h₅.le h₆.le
  have hp : 0 ≤ (v:ℤ)^2*h := by positivity
  fin_cases i <;> simp [levels,sl,offst,abs_le] <;>
    constructor <;> linarith

def delta (T : Ix → ℤ) (i j : Ix) : ℕ := if i=j then 1 else (T i-T j).natAbs

def excluded (u v : ℕ) (T : Ix → ℤ) : ℕ :=
  (2*u*v) * (∏ i : Ix, ∏ j : Ix, delta T i j)

lemma excluded_bounds {X u v h : ℕ} (hx : 16 ≤ X) (hb : ProbeSieve.ValidBase X u v h)
    (hi : separate X u v h) :
    0 < excluded u v (levels X u v h) ∧ excluded u v (levels X u v h) ≤ X^100 := by
  have hb' := hb
  obtain ⟨hv,hvu,hs,hh,hhu⟩ := hb'
  have hu : 0 < u := hv.trans hvu
  have hull : 4*u ≤ X := by nlinarith [sq_nonneg ((u:ℤ)-4)]
  have hD (i j : Ix) : delta (levels X u v h) i j ≤ X^2 := by
    unfold delta
    split
    · exact Nat.one_le_pow _ _ (by omega)
    · have hh₁ := abs_le.mp (level_bound hx hb i)
      have hh₂ := abs_le.mp (level_bound hx hb j)
      have hu' : 4*(u:ℤ) ≤ X := by exact_mod_cast hull
      have hq := mul_le_mul_of_nonneg_left hu' (Int.natCast_nonneg X)
      have hq' : (4:ℤ)*X*u ≤ (X:ℤ)^2 := by linarith
      have hh' : |levels X u v h i-levels X u v h j| ≤ (X:ℤ)^2 := by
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

def forbidden (u v : ℕ) (T : Ix → ℤ) (p : ℕ) : Finset ℕ :=
  univ.image (fun i : Ix => ((T i : ZMod p) * ((u*v:ℕ):ZMod p)⁻¹).val)

lemma excluded_unit {u v p : ℕ} {T : Ix → ℤ} (hn : ¬ p ∣ excluded u v T) :
    ¬p ∣ 2*u*v := fun h => hn (dvd_mul_of_dvd_left h _)

lemma valid_forbidden (X u v : ℕ) (T : Ix → ℤ) :
    ProbeSieve.Valid (ProbeSieve.ps X (excluded u v T)) (forbidden u v T) 6 := by
  intro p hp
  obtain ⟨hp,_,hn⟩ := mem_filter.mp hp
  letI : Fact p.Prime := ⟨(Nat.mem_primesLE.mp hp).2⟩
  have hup : ((u*v:ℕ):ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    apply excluded_unit hn
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hd _
  unfold forbidden
  constructor
  · exact image_subset_iff.mpr (fun i _ => mem_range.mpr (ZMod.val_lt _))
  · have hi : Function.Injective
        (fun i : Ix => ((T i : ZMod p) * ((u*v:ℕ):ZMod p)⁻¹).val) := by
      intro i j he
      by_contra hij
      have h₁ : (T i : ZMod p) = (T j : ZMod p) :=
        mul_right_cancel₀ (inv_ne_zero hup) (ZMod.val_injective p he)
      have h₂ : (p:ℤ) ∣ T i-T j := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h₁, sub_self]
      have hd : p ∣ delta T i j := by
        simp only [delta, if_neg hij]
        simpa using Int.natAbs_dvd_natAbs.mpr h₂
      have hleft := Finset.dvd_prod_of_mem (delta T i) (mem_univ j)
      have hright := Finset.dvd_prod_of_mem (fun k => ∏ j : Ix, delta T k j) (mem_univ i)
      exact hn (dvd_mul_of_dvd_right (hd.trans (hleft.trans hright)) _)
    rw [card_image_of_injective _ hi]
    simp [Ix]

lemma coeff_dvd (u v : ℕ) (i : Ix) : (coeff u v i).natAbs ∣ 2*u*v := by
  have h₁ : 2*u ∣ 2*u*v := dvd_mul_right _ _
  have h₂ : 2*v ∣ 2*u*v := by rw [mul_right_comm 2 u v]; exact dvd_mul_right _ _
  fin_cases i <;> simp [coeff,Int.natAbs_mul] <;> first | exact h₁ | exact h₂

def viable (u v g : ℕ) (T : Ix → ℤ) : Prop :=
  ∀ i : Ix, ∃ q : ℕ, Nat.Prime q ∧
    (g:ℤ)*(u*v:ℕ) - T i = coeff u v i * q

lemma gates {N u v h g : ℕ} (hg : rayOK N u v h g) :
    viable u v g (levels (2*N) u v h) := by
  obtain ⟨a,b,d,⟨ha,ha'⟩,⟨hb,hb'⟩,⟨hd,hd'⟩,e₁,e₂,e₃⟩ := hg
  have haN : a+1 ≤ N := by have := ha'.pos; omega
  have hbN : b+1 ≤ N := by have := hb'.pos; omega
  have hdN : d+1 ≤ N := by have := hd'.pos; omega
  have A : 2*(a:ℤ) = (h:ℤ)*v+(g:ℤ)*u := by exact_mod_cast e₁
  have B : 2*(b:ℤ)+(g:ℤ)*v = (h:ℤ)*u := by exact_mod_cast e₂
  have D : 2*(d:ℤ) = (h:ℤ)*u+(g:ℤ)*v := by exact_mod_cast e₃
  have ah := congrArg (fun z : ℤ => z*v) A
  have bh := congrArg (fun z : ℤ => z*u) B
  have dh := congrArg (fun z : ℤ => z*u) D
  intro i
  fin_cases i
  · refine ⟨b+1,hb,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [bh]
  · refine ⟨d+1,hd,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [dh]
  · refine ⟨N-(d+1),hd',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub hdN]
    linarith only [dh]
  · refine ⟨N-(b+1),hb',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub hbN]
    linarith only [bh]
  · refine ⟨a+1,ha,?_⟩
    simp [levels,sl,offst,coeff]
    linarith only [ah]
  · refine ⟨N-(a+1),ha',?_⟩
    simp [levels,sl,offst,coeff,Nat.cast_sub haN]
    linarith only [ah]

def exceptions (X u v : ℕ) (T : Ix → ℤ) : Finset ℕ :=
  (univ ×ˢ Icc 1 ⌊ProbeSieve.cut X⌋₊).image fun t : Ix × ℕ =>
    (coeff u v t.1*t.2 + T t.1).toNat / (u*v)

lemma exceptions_bound (X u v : ℕ) (T : Ix → ℤ) :
    (exceptions X u v T).card ≤ 6*⌊ProbeSieve.cut X⌋₊ :=
  card_image_le.trans (by simp [Ix,Nat.card_Icc])

lemma exception_of_hit {X u v g p : ℕ} {T : Ix → ℤ} (hu : 0 < u) (hv : 0 < v)
    (hgood : viable u v g T) (hp : p ∈ ProbeSieve.ps X (excluded u v T))
    (hz : ProbeSieve.hit (forbidden u v T) p g) : g ∈ exceptions X u v T := by
  obtain ⟨hpa,_,hnd⟩ := mem_filter.mp hp
  obtain ⟨hpb,hpr⟩ := Nat.mem_primesLE.mp hpa
  letI : Fact p.Prime := ⟨hpr⟩
  have hC : ((u*v:ℕ):ZMod p) ≠ 0 := by
    intro h
    apply excluded_unit hnd
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp h) _
  obtain ⟨i,_,hi⟩ := mem_image.mp hz
  have hz' : (g:ZMod p) = (T i:ZMod p) * ((u*v:ℕ):ZMod p)⁻¹ := by
    apply ZMod.val_injective p
    rw [ZMod.val_natCast]
    exact hi.symm
  obtain ⟨q,hq,he⟩ := hgood i
  have hZ : (((g:ℤ)*(u*v:ℕ) - T i : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,hz',
      mul_assoc,inv_mul_cancel₀ hC,mul_one,sub_self]
  rw [he,Int.cast_mul,Int.cast_natCast] at hZ
  have hcf : (coeff u v i : ZMod p) ≠ 0 := by
    intro hz₁
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz₁
    have hh : p ∣ (coeff u v i).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr h'
    exact excluded_unit hnd (hh.trans (coeff_dvd u v i))
  have hd : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hZ).resolve_left hcf)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hq).mp hd
  refine mem_image.mpr ⟨(i,p),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hpr.pos,hpb⟩⟩,?_⟩
  change (coeff u v i*p + T i).toNat / (u*v) = g
  rw [← he, sub_add_cancel, ← Nat.cast_mul, Int.toNat_natCast, Nat.mul_div_cancel _ (Nat.mul_pos hu hv)]

def rays (N u v h : ℕ) : Finset ℕ :=
  (range (ProbeSieve.Width (2*N) u)).filter fun g => rayOK N u v h g

lemma sift_rays {N u v h : ℕ} (hu : 0 < u) (hv : 0 < v) :
    let X := 2*N
    let T := levels X u v h
    ((rays N u v h).card:ℝ) ≤
      (ProbeSieve.sift (ProbeSieve.Width X u) (ProbeSieve.ps X (excluded u v T))
        (forbidden u v T)).card + 12 * ProbeSieve.cut X := by
  intro X T
  let P := ProbeSieve.ps X (excluded u v T)
  let R := forbidden u v T
  let S := ProbeSieve.sift (ProbeSieve.Width X u) P R
  have sub : rays N u v h ⊆ S ∪ exceptions X u v T := by
    intro g hg
    obtain ⟨hg,hr⟩ := mem_filter.mp hg
    by_cases hn : ∀ p ∈ P, ¬ProbeSieve.hit R p g
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,hn⟩)
    push Not at hn
    obtain ⟨p,hp,hz⟩ := hn
    exact mem_union_right _ (exception_of_hit hu hv (gates hr) hp hz)
  have hh : (rays N u v h).card ≤ S.card + 6*⌊ProbeSieve.cut X⌋₊ :=
    (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (exceptions_bound X u v T) _))
  have hhr : ((rays N u v h).card:ℝ) ≤ S.card + 6*(⌊ProbeSieve.cut X⌋₊:ℝ) := by
    exact_mod_cast hh
  have hp : 0 ≤ ProbeSieve.cut X := (Real.exp_pos _).le
  change ((rays N u v h).card:ℝ) ≤ S.card + 12 * ProbeSieve.cut X
  linarith only [hhr,Nat.floor_le hp,hp]

def Uset (X : ℕ) := Icc 2 (Nat.sqrt X)
def Vset (u : ℕ) := Icc 1 (u-1)

def Hset (X u v : ℕ) : Finset ℕ :=
  (range (ProbeSieve.Width X u)).filter (ProbeSieve.ValidBase X u v)

def cell (N u v h : ℕ) : Finset Quad :=
  (rays N u v h).biUnion fun g => orbit (canon u v h g)

def band (N u v : ℕ) := (Hset (2*N) u v).biUnion (cell N u v)
def cone (N u : ℕ) := (Vset u).biUnion (band N u)
def cloud (N : ℕ) := (Uset (2*N)).biUnion (cone N)

lemma le_cover (N : ℕ) : proper (squares (prev N)) ⊆ cloud N := by
  intro q hq
  obtain ⟨u,v,h,g,hv,hvu,hs,hh,hhu,hgu,hr,hm⟩ := all_captured hq
  have hu : 0 < u := hv.trans hvu
  have wh : h < ProbeSieve.Width (2*N) u :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr hhu.le)
  have wg : g < ProbeSieve.Width (2*N) u :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hu).mpr hgu.le)
  refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr (by rwa [← sq])⟩,?_⟩
  refine mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨hv,by omega⟩,?_⟩
  refine mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨mem_range.mpr wh,hv,hvu,hs,hh,hhu⟩,?_⟩
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr wg,hr⟩,hm⟩

lemma cell_bound (N u v h : ℕ) : (cell N u v h).card ≤ (rays N u v h).card*4 := by
  refine card_biUnion_le_card_mul _ _ 4 (fun g _ => ?_)
  unfold orbit
  iterate 3
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_singleton _).le

lemma aggregate (I : Finset ℕ) (F : ℕ → Finset Quad)
    {x : ℝ} (hx : 0 ≤ x) (B : ℕ → ℝ)
    (h : ∀ i ∈ I, ((F i).card:ℝ)*x ≤ B i) :
    ((I.biUnion F).card:ℝ)*x ≤ ∑ i ∈ I, B i := by
  have hh : ((I.biUnion F).card:ℝ) ≤ ∑ i ∈ I, ((F i).card:ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (mul_le_mul_of_nonneg_right hh hx).trans ?_
  rw [sum_mul]
  exact sum_le_sum h

lemma uniform_aggregate (I : Finset ℕ) (F : ℕ → Finset Quad)
    {x : ℝ} (hx : 0 ≤ x) {B : ℝ} (hB : 0 ≤ B) {n : ℕ} (hn : I.card ≤ n)
    (h : ∀ i ∈ I, ((F i).card:ℝ)*x ≤ B) :
    ((I.biUnion F).card:ℝ)*x ≤ n*B := by
  refine (aggregate I F hx (fun _ => B) h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hB

lemma split_band {N u v : ℕ} (hX : 16 ≤ 2*N) (hv : 0 < v) (hvu : v < u)
    (hL : 1 ≤ Real.log ((2*N:ℕ):ℝ))
    (hw : Real.log ((2*N:ℕ):ℝ)^6 ≤ (ProbeSieve.Width (2*N) u:ℝ))
    (hr : ∀ h ∈ Hset (2*N) u v, separate (2*N) u v h →
      ((rays N u v h).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
        (ProbeSieve.Width (2*N) u:ℝ) * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ)) :
    ((band N u v).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
      148 * (ProbeSieve.Width (2*N) u:ℝ)^2 * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  let X := 2*N
  let W := ProbeSieve.Width X u
  let L := Real.log (X:ℝ)
  let J := L^(1/4:ℝ)
  let H := Hset X u v
  let P := H.filter (separate X u v)
  let Q := H.filter (fun h => ¬separate X u v h)
  have hL' : 1 ≤ L := hL
  have hJ : 1 ≤ J := Real.one_le_rpow hL' (by norm_num)
  have hJ' : 0 ≤ J := zero_le_one.trans hJ
  have hx : 0 ≤ L^6 := by positivity
  have hp : P.card ≤ W :=
    (card_filter_le _ _).trans ((card_filter_le _ _).trans_eq (card_range _))
  have hq : Q.card ≤ 36 := bad_count hX hv hvu H
  have hC (h : ℕ) : ((cell N u v h).card:ℝ) ≤ (rays N u v h).card*4 := by
    exact_mod_cast cell_bound N u v h
  have hgood : ((P.biUnion (cell N u v)).card:ℝ)*L^6 ≤ W*(4*(W:ℝ)*J) := by
    refine uniform_aggregate P _ hx (by positivity) hp ?_
    intro h hh
    obtain ⟨hh,hsep⟩ := mem_filter.mp hh
    have ht : ((rays N u v h).card:ℝ)*L^6 ≤ W*J := hr h hh hsep
    linarith only [ht,mul_le_mul_of_nonneg_right (hC h) hx]
  have hbad : ((Q.biUnion (cell N u v)).card:ℝ)*L^6 ≤ ((36:ℕ):ℝ)*(4*(W:ℝ)^2*J) := by
    refine uniform_aggregate Q _ hx (by positivity) hq ?_
    intro h _
    have hr' : (rays N u v h).card ≤ W := (card_filter_le _ _).trans_eq (card_range _)
    have hct : ((cell N u v h).card:ℝ) ≤ W*(4:ℝ) :=
      (hC h).trans (by exact_mod_cast Nat.mul_le_mul_right 4 hr')
    calc
      _ ≤ ((W:ℝ)*4)*W := mul_le_mul hct hw hx (by positivity)
      _ = 4*(W:ℝ)^2 := by ring
      _ ≤ 4*(W:ℝ)^2*J := le_mul_of_one_le_right (by positivity) hJ
  have hsub : band N u v ⊆ (P.biUnion (cell N u v)) ∪ (Q.biUnion (cell N u v)) := by
    intro q hq'
    obtain ⟨h,hh,hc⟩ := mem_biUnion.mp hq'
    by_cases hs : separate X u v h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,hs⟩,hc⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hh,hs⟩,hc⟩)
  have hub : ((band N u v).card:ℝ) ≤
      (P.biUnion (cell N u v)).card + ((Q.biUnion (cell N u v)).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change ((band N u v).card:ℝ)*L^6 ≤ 148*(W:ℝ)^2*J
  norm_num only [Nat.cast_ofNat] at hbad
  linarith only [hgood,hbad,mul_le_mul_of_nonneg_right hub hx]

lemma tend_double : Tendsto (fun N : ℕ => 2*N) atTop atTop := by
  exact tendsto_atTop_mono (fun i : ℕ => (show id i ≤ 2*i by change i ≤ _; omega)) tendsto_id

lemma uniform_band :
    ∀ᶠ N : ℕ in atTop, ∀ u ∈ Uset (2*N), ∀ v ∈ Vset u,
      ((band N u v).card:ℝ) * Real.log ((2*N:ℕ):ℝ)^6 ≤
        148 * (ProbeSieve.Width (2*N) u:ℝ)^2 * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  have hup := ProbeSieve.upper
  unfold ProbeSieve.Upper at hup
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tend_double.eventually hup,tend_double.eventually ProbeSieve.scale,
    tend_double.eventually (eventually_ge_atTop 16),
    tend_double.eventually (ht.eventually (eventually_ge_atTop 1))] with N hu hsc hx hl
  intro u hu' v hv'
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
  refine split_band hx hv (by omega) hl hscale ?_
  intro h hh hsep
  have hb := (mem_filter.mp hh).2
  obtain ⟨hd,hd'⟩ := excluded_bounds hx hb hsep
  exact hu _ _ 6 _ _ hw.1 hw.2 hd hd' (by decide) (by decide)
    (valid_forbidden (2*N) u v (levels (2*N) u v h)) (sift_rays (by omega) hv)

lemma logarithm : Tendsto (fun N : ℕ => Real.log ((2*N:ℕ):ℝ)) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp tend_double

theorem collision_bound :
    ∀ᶠ N : ℕ in atTop,
      ((proper (squares (prev N))).card:ℝ)*Real.log ((2*N:ℕ):ℝ)^6 ≤
        1480 * ((2*N:ℕ):ℝ)^2 * Real.log ((2*N:ℕ):ℝ) * Real.log ((2*N:ℕ):ℝ)^(1/4:ℝ) := by
  filter_upwards [uniform_band,logarithm.eventually (eventually_ge_atTop 1)]
    with N hN hL
  let X := 2*N
  let L := Real.log (X:ℝ)
  let J := L^(1/4:ℝ)
  have hl : 1 ≤ L := hL
  have hx : 0 ≤ L^6 := by positivity
  have hJ : 0 ≤ J := Real.rpow_nonneg (zero_le_one.trans hl) _
  have hcone (u : ℕ) (hu : u ∈ Uset X) : ((cone N u).card:ℝ)*L^6 ≤
      (u:ℝ) * (148*(ProbeSieve.Width X u:ℝ)^2*J) := by
    refine uniform_aggregate (Vset u) (band N u) hx (by positivity) ?_ (hN u hu)
    unfold Vset
    rw [Nat.card_Icc]
    omega
  have hsum := aggregate (Uset X) (cone N) hx
    (fun u => (u:ℝ) * (148*(ProbeSieve.Width X u:ℝ)^2*J)) hcone
  have hwidth : (∑ u ∈ Uset X, (u:ℝ)*(ProbeSieve.Width X u:ℝ)^2) ≤
      10*(X:ℝ)^2*L := ProbeSieve.width_sum X hl
  have hc : ((proper (squares (prev N))).card:ℝ) ≤ (cloud N).card := by
    exact_mod_cast card_le_card (le_cover N)
  refine (mul_le_mul_of_nonneg_right hc hx).trans (hsum.trans ?_)
  change _ ≤ 1480*(X:ℝ)^2*L*J
  calc
    _ = 148*(∑ u ∈ Uset X, (u:ℝ)*(ProbeSieve.Width X u:ℝ)^2)*J := by
      rw [mul_sum,sum_mul]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ 148*(10*(X:ℝ)^2*L)*J := by gcongr
    _ = _ := by ring

lemma absorb {P M N L : ℝ} (hL : 1 ≤ L) (hJ : 6000 ≤ L^(1/4:ℝ))
    (hP : P * L^6 ≤ 1480 * (2*N)^2 * L * L^(1/4:ℝ))
    (hM : N^2 ≤ M^2 * L^4 * Real.sqrt L) : P ≤ M^2 := by
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let J := L^(1/4:ℝ)
  have hJ' : 0 < J := Real.rpow_pos_of_pos hL' _
  have hsq : J^2 = Real.sqrt L := by
    unfold J
    rw [← Real.rpow_mul_natCast hL'.le,Real.sqrt_eq_rpow]
    norm_num
  have h4 : J^4 = L := by
    rw [show 4 = 2*2 by rfl,pow_mul,hsq,Real.sq_sqrt hL'.le]
  apply le_of_mul_le_mul_right _ (pow_pos hL' 6)
  refine hP.trans ?_
  calc
    _ = 5920*N^2*L*J := by unfold J; ring
    _ ≤ J*(M^2*L^4*Real.sqrt L)*L*J := by
      have hlt : 5920 ≤ J := le_trans (by norm_num : (5920:ℝ) ≤ 6000) hJ
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hlt hM (sq_nonneg _) hJ'.le) hL'.le) hJ'.le
    _ = M^2*L^5*J^4 := by rw [← hsq]; ring
    _ = M^2*L^6 := by rw [h4]; ring

theorem dense_case :
    ∀ᶠ N : ℕ in atTop, let L := Real.log ((2*N:ℕ):ℝ)
    (N:ℝ)^2 ≤ ((reps N).card:ℝ)^2*L^4*Real.sqrt L →
    ((reps N).card:ℝ)^2 ≤ 3*((radii (prev N)).card:ℝ) := by
  have hj := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp logarithm
  filter_upwards [collision_bound,logarithm.eventually (eventually_ge_atTop 1),
    hj.eventually (eventually_ge_atTop 6000)] with N hN hL hJ
  intro L hM
  apply goal_of_proper
  have hu : ((proper (squares (prev N))).card:ℝ)*L^6 ≤
      1480*(2*(N:ℝ))^2*L*L^(1/4:ℝ) := by
    change ((proper (squares (prev N))).card:ℝ)*L^6 ≤ 1480*((2*N:ℕ):ℝ)^2*L*L^(1/4:ℝ) at hN
    rw [Nat.cast_mul,Nat.cast_ofNat] at hN
    exact hN
  have he : ((proper (squares (prev N))).card:ℝ) ≤ ((reps N).card:ℝ)^2 :=
    absorb hL hJ hu hM
  have he' : (proper (squares (prev N))).card ≤ (reps N).card^2 := by exact_mod_cast he
  exact he'.trans (Nat.le_add_right _ _)

theorem small_or_dense :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let A := S.image (fun x => x-1)
    let T := A ×ˢ A
    let R := T.image fun v => v.1^2 + v.2^2
    let L := Real.log ((2*N:ℕ):ℝ)
    S.card ≤ 6 ∨ (N:ℝ)^2 ≤ M^2*L^4*Real.sqrt L →
    M^2 ≤ 3*(R.card:ℝ) := by
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp dense_case
  refine ⟨N₀,?_⟩
  intro N hn _ S M A T R L H
  rcases H with h|h
  · exact small N h
  · exact hN₀ N hn h

end

end PredecessorRadii
