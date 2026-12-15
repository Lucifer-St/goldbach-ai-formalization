import R5CircleDense

/-! Exact orbit counts for Paper D. Work in squared coordinates B = squares A.
    The sum and the swap on pairs then agree with the conventions of
    PredecessorRadii.proper, so the original sieve bound applies directly. -/

open Finset PredecessorRadii
open scoped Pointwise
namespace RadiusLoss

def ordered (B : Finset ℕ) (n : ℕ) :=
  (pairs B).filter fun p => p.1 + p.2 = n

def sortedPairs (B : Finset ℕ) (n : ℕ) :=
  (ordered B n).filter fun p => p.1 ≤ p.2

def m (B : Finset ℕ) (n : ℕ) := (sortedPairs B n).card
def ε (B : Finset ℕ) (n : ℕ) := (B.filter fun x => x+x=n).card

theorem diag_le (B : Finset ℕ) (n : ℕ) : ε B n ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have := (mem_filter.mp hx).2
  have := (mem_filter.mp hy).2
  omega

theorem m_pos (B : Finset ℕ) {n : ℕ} (hn : n ∈ B + B) : 1 ≤ m B n := by
  apply card_pos.mpr
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hn
  rcases le_total x y with h|h
  · exact ⟨(x,y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rfl⟩,h⟩⟩
  · exact ⟨(y,x), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,add_comm _ _⟩,h⟩⟩

theorem ordered_count (B : Finset ℕ) (n : ℕ) :
    (ordered B n).card + ε B n = 2*m B n := by
  let U := sortedPairs B n
  let V := (ordered B n).filter fun p => p.2 ≤ p.1
  have hv : U.image Prod.swap = V := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,hh,he⟩ := mem_image.mp h
      change (b,a) = (x,y) at he
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      subst x
      subst y
      obtain ⟨hh,hle⟩ := mem_filter.mp hh
      obtain ⟨hh,heq⟩ := mem_filter.mp hh
      obtain ⟨ha,hb⟩ := mem_product.mp hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,
        (add_comm b a).trans heq⟩,hle⟩
    · intro h
      obtain ⟨hh,hle⟩ := mem_filter.mp h
      obtain ⟨hh,heq⟩ := mem_filter.mp hh
      obtain ⟨hx,hy⟩ := mem_product.mp hh
      exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,
        (add_comm y x).trans heq⟩,hle⟩,rfl⟩
  have hc : V.card = U.card := by
    rw [← hv, card_image_of_injective _ (fun _ _ h => by simpa using congrArg Prod.swap h)]
  have hu : U ∪ V = ordered B n := by
    ext p
    simp only [U, V, sortedPairs, mem_union, mem_filter, ← and_or_left, le_total, and_true]
  have hi : U ∩ V = (B.filter fun x => x+x=n).image (fun x => (x,x)) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      have hxy : x = y := le_antisymm (mem_filter.mp ha).2 (mem_filter.mp hb).2
      subst y
      obtain ⟨hp,he⟩ := mem_filter.mp (mem_filter.mp ha).1
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨(mem_product.mp hp).1,he⟩,rfl⟩
    · intro h
      obtain ⟨z,hz,he⟩ := mem_image.mp h
      obtain ⟨hx,hy⟩ := Prod.mk.inj he
      subst x
      subst y
      obtain ⟨hz,hh⟩ := mem_filter.mp hz
      have ho : (z,z) ∈ ordered B n := mem_filter.mpr ⟨mem_product.mpr ⟨hz,hz⟩,hh⟩
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨ho,le_rfl⟩,mem_filter.mpr ⟨ho,le_rfl⟩⟩
  have h := card_union_add_card_inter U V
  rw [hu,hi,card_image_of_injective _ (fun _ _ he => congrArg Prod.fst he),hc,← two_mul] at h
  exact h

theorem proper_count (B : Finset ℕ) :
    (proper B).card + 2*B.card^2 = B.addEnergy B + B.card := by
  let d := (pairs B).image (fun p => (p,p))
  let s := (pairs B).image (fun p => (p,p.swap))
  have hd : d.card = B.card^2 := by
    unfold d pairs
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_product,sq]
  have hs : s.card = B.card^2 := by
    unfold s pairs
    rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),card_product,sq]
  have hi : d ∩ s = B.image (fun x => ((x,x),(x,x))) := by
    ext p
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := mem_inter.mp h
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp ha
      obtain ⟨q,_,he⟩ := mem_image.mp hb
      have hq : q = (x,y) := congrArg Prod.fst he
      subst q
      have hxy : y=x := congrArg (fun r => r.2.1) he
      subst y
      exact mem_image.mpr ⟨x,(mem_product.mp hp).1,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hh : (x,x) ∈ pairs B := mem_product.mpr ⟨hx,hx⟩
      exact mem_inter.mpr ⟨mem_image.mpr ⟨(x,x),hh,rfl⟩,mem_image.mpr ⟨(x,x),hh,rfl⟩⟩
  have hu : collisions B = proper B ∪ (d ∪ s) := by
    ext p
    constructor
    · intro hp
      have hmem : p.1 ∈ pairs B := (mem_product.mp (mem_filter.mp hp).1).1
      by_cases h : p.2 = p.1
      · exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨p.1,hmem,Prod.ext rfl h.symm⟩))
      by_cases h' : p.2 = p.1.swap
      · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨p.1,hmem,Prod.ext rfl h'.symm⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨hp,h,h'⟩)
    · intro h
      rcases mem_union.mp h with h|h
      · exact (mem_filter.mp h).1
      rcases mem_union.mp h with h|h
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hq⟩,rfl⟩
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        obtain ⟨hx,hy⟩ := mem_product.mp hq
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hx,hy⟩,
          mem_product.mpr ⟨hy,hx⟩⟩,add_comm _ _⟩
  have hdis : Disjoint (proper B) (d ∪ s) := by
    apply disjoint_left.mpr
    intro p hp h
    rcases mem_union.mp h with h|h
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2.1 rfl
    · obtain ⟨q,_,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hp).2.2 rfl
  have hc := card_union_add_card_inter d s
  rw [hi,card_image_of_injective _ (fun _ _ h => congrArg (fun p => p.1.1) h),hd,hs] at hc
  rw [addEnergy_eq_card_filter]
  change _ = (collisions B).card + B.card
  rw [hu,card_union_of_disjoint hdis]
  omega

theorem sum_ordered (B : Finset ℕ) :
    ∑ n ∈ B + B, (ordered B n).card = B.card^2 := by
  have h : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) (pairs B) (B + B : Finset ℕ) := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_add.mpr ⟨_,hx,_,hy,rfl⟩
  calc
    _ = (pairs B).card := (card_eq_sum_card_fiberwise h).symm
    _ = _ := by rw [pairs,card_product,sq]

theorem sum_diag (B : Finset ℕ) : ∑ n ∈ B + B, ε B n = B.card := by
  have h : Set.MapsTo (fun x : ℕ => x+x) B (B + B : Finset ℕ) := by
    intro x hx
    exact mem_add.mpr ⟨x,hx,x,hx,rfl⟩
  exact (card_eq_sum_card_fiberwise h).symm

theorem sum_m (B : Finset ℕ) :
    2 * ∑ n ∈ B + B, m B n = B.card^2 + B.card := by
  rw [mul_sum]
  simp_rw [← ordered_count]
  rw [sum_add_distrib,sum_ordered,sum_diag]

theorem arithmetic {t a e : ℕ} (ha : 1 ≤ a) (he : e ≤ 1) (ht : t+e=2*a) :
    t^2 + e = 4*((a-1)*(a-e)) + 2*t ∧
    a-1 ≤ (a-1)*(a-e) ∧ 2*(a-1) ≤ (a-1)*(a-e)+e := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha
  subst a
  interval_cases e
  · rw [show t = 2*(1+k) by omega, show 1+k-1=k by omega, Nat.sub_zero]
    refine ⟨by ring, ?_, ?_⟩
    · nlinarith
    · cases k <;> nlinarith
  · rw [show t = 1+2*k by omega, show 1+k-1=k by omega]
    refine ⟨by ring, ?_, ?_⟩
    · cases k <;> nlinarith
    · cases k <;> nlinarith

def term (B : Finset ℕ) (n : ℕ) := (m B n-1)*(m B n-ε B n)

theorem energy_formula (B : Finset ℕ) :
    (proper B).card = 4 * ∑ n ∈ B + B, term B n := by
  have h (n : ℕ) (hn : n ∈ B + B) :
      (ordered B n).card^2 + ε B n = 4*term B n + 2*(ordered B n).card :=
    (arithmetic (m_pos B hn) (diag_le B n) (ordered_count B n)).1
  have hs := sum_congr (rfl : B + B = B + B) h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_ordered,sum_diag] at hs
  have hE := proper_count B
  rw [addEnergy_eq_sum_sq'] at hE
  change (proper B).card + 2*B.card^2 =
    (∑ n ∈ B + B, (ordered B n).card^2) + B.card at hE
  omega

def loss (A : Finset ℕ) := A.card*(A.card+1)/2 - (radii A).card
def energy (A : Finset ℕ) := (proper (squares A)).card

theorem total (B : Finset ℕ) :
    (∑ n ∈ B + B, (m B n-1)) + (B+B).card = ∑ n ∈ B + B, m B n := by
  calc
    _ = ∑ n ∈ B + B, ((m B n-1)+1) := by rw [sum_add_distrib]; simp
    _ = _ := sum_congr rfl (fun n hn => Nat.sub_add_cancel (m_pos B hn))

theorem loss_formula (A : Finset ℕ) :
    loss A = ∑ n ∈ squares A + squares A, (m (squares A) n-1) := by
  have h := sum_m (squares A)
  have ht := total (squares A)
  rw [squares_card] at h
  rw [sum_squares] at ht h ⊢
  rw [loss, mul_add, mul_one, ← sq]
  omega

theorem bounds (A : Finset ℕ) :
    2*(radii A).card ≤ A.card^2 + A.card ∧ 4*loss A ≤ energy A ∧
    8*loss A ≤ energy A + 4*A.card ∧ 4*A.card^2 ≤ 8*(radii A).card + energy A := by
  have h (n : ℕ) (hn : n ∈ squares A + squares A) :
      m (squares A) n - 1 ≤ term (squares A) n ∧
      2*(m (squares A) n - 1) ≤ term (squares A) n + ε (squares A) n :=
    (arithmetic (m_pos _ hn) (diag_le _ n) (ordered_count _ n)).2
  have h1 := sum_le_sum (s := squares A + squares A) (fun n hn => (h n hn).1)
  have h2 := sum_le_sum (s := squares A + squares A) (fun n hn => (h n hn).2)
  rw [← mul_sum,sum_add_distrib,sum_diag,squares_card] at h2
  have ht := total (squares A)
  have hm := sum_m (squares A)
  rw [squares_card] at hm
  rw [loss_formula,energy,energy_formula]
  rw [sum_squares] at h1 h2 ht hm ⊢
  omega

end RadiusLoss
#print axioms RadiusLoss.loss_formula
#print axioms RadiusLoss.energy_formula
#print axioms RadiusLoss.bounds
