import SingularMatch
import FrontierModel.ClassModel
/- Factor reindexing adapted from the published GrhGoldbachExceptionDensity. -/
namespace SignedDensity
open Finset ArithmeticFunction GoldbachDensity FrontierModel FrontierModel.ModelCount
open scoped BigOperators
private theorem totient_primeSupport {S : Finset ℕ} (hS : ∀ p∈S, Nat.Prime p) :
    (modulusOf S).totient = ∏ p∈S,(p-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [modulusOf]
  | insert p S hp ih =>
    have hP := hS p (mem_insert_self ..)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    change (∏ q ∈ insert p S,q).totient = _
    rw [prod_insert hp,prod_insert hp,Nat.totient_mul,Nat.totient_prime hP,← ih hS']
    · rfl
    · apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hP (hS' q hq)).mpr (fun e => hp (e ▸ hq))


noncomputable def ratTerm (n q : Nat) : ℝ := (((moebius q:ℤ):ℝ)/(q.totient:ℝ))^2*ram q n

private theorem kluyver_support (n : Nat) (S : Finset Nat) (hp : ∀p∈S,Nat.Prime p) :
    ram (∏ p∈S,p) n = ∏ p∈S, ((if p∣n then (p:ℝ) else 0)-1) := by
  induction S using Finset.induction_on with
  | empty => simp [PowerSavingGap.ram_one]
  | insert p S out ih =>
    have pr := hp p (mem_insert_self ..)
    have rest : ∀q∈S,Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have cop : p.Coprime (∏ q∈S,q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
      (Nat.coprime_primes pr (rest q hq)).mpr (fun eq => out (eq ▸ hq)))
    rw [prod_insert out,prod_insert out,PowerSavingGap.ram_mul_of_coprime n cop,ih rest,
      PowerSavingGap.ram_prime n pr]

private theorem ratTerm_support (n : Nat) {S : Finset Nat} (hS : ∀ p∈S, Nat.Prime p) :
    ratTerm n (modulusOf S)=localProduct n S := by
  let q:=modulusOf S
  have hF : q.primeFactors=S := Nat.primeFactors_prod hS
  have hsquare : Squarefree q := by
    have h:=Nat.squarefree_prod_primeFactors q
    rw [hF] at h;exact h
  have hμ : ((moebius q:ℤ):ℝ)^2=1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hsquare
  have hφ : (q.totient:ℝ)=∏ p∈S, ((p:ℝ)-1) := by
    rw [show q.totient=∏ p∈S,(p-1) from totient_primeSupport hS,Nat.cast_prod]
    apply prod_congr rfl
    intro p hp;rw [Nat.cast_sub (hS p hp).one_le,Nat.cast_one]
  change (((moebius q:ℤ):ℝ)/(q.totient:ℝ))^2 * ram q n = _
  rw [div_pow,hμ,hφ,show ram q n = _ from kluyver_support n S hS,←Finset.prod_pow]
  unfold localProduct
  rw [one_div_mul_eq_div,←Finset.prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  by_cases h : p∣n
  · simp [localTerm,h,field]
  · simp [localTerm,h]

theorem model_singular_eq (n P : Nat) : sing P n=truncatedSingular n P := by
  classical
  let T := (Icc 1 P).filter Squarefree
  let U := ((primesThrough P).powerset).filter (fun s => modulusOf s ≤ P)
  have hprime {s : Finset ℕ} (hs : s ∈ U) : ∀ p∈s,Nat.Prime p :=
    fun p hp => (mem_filter.mp ((mem_powerset.mp (mem_filter.mp hs).1) hp)).2
  have hF {s : Finset ℕ} (hs : s ∈ U) : (modulusOf s).primeFactors = s :=
    Nat.primeFactors_prod (hprime hs)
  have heq : T = U.image modulusOf := by
    ext q
    constructor
    · intro h
      obtain ⟨hi,hsq⟩ := mem_filter.mp h
      obtain ⟨hql,hqu⟩ := mem_Icc.mp hi
      have he : modulusOf q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hsq
      refine mem_image.mpr ⟨q.primeFactors,mem_filter.mpr ⟨mem_powerset.mpr ?_,by rwa [he]⟩,he⟩
      intro p hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hp).trans hqu)),
        (Nat.mem_primeFactors.mp hp).1⟩
    · intro h
      obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      have hsqp := Nat.squarefree_prod_primeFactors (modulusOf s)
      rw [hF hs] at hsqp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨prod_pos (fun p hp => (hprime hs p hp).pos),
        (mem_filter.mp hs).2⟩,hsqp⟩
  have hinj : Set.InjOn modulusOf (U:Set (Finset ℕ)) := by
    intro s hs t ht he
    exact (hF hs).symm.trans ((congrArg Nat.primeFactors he).trans (hF ht))

  rw [sing_eq]
  change (∑ q∈Icc 1 P, ratTerm n q)=_
  calc
    _ = ∑ q∈T, ratTerm n q := by
      symm; apply sum_subset (filter_subset ..)
      intro q hq hnq
      have h : ¬Squarefree q := fun h => hnq (mem_filter.mpr ⟨hq,h⟩)
      simp [ratTerm,moebius_eq_zero_of_not_squarefree h]
    _ = ∑ s∈U, ratTerm n (modulusOf s) := by rw [heq,sum_image hinj]
    _ = ∑ s∈U, localProduct n s := sum_congr rfl (fun s hs => ratTerm_support n (hprime hs))
    _ = _ := sum_filter ..

theorem model_singular_rate {ε : ℝ} (he : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ n Q : Nat, 0<n → Even n → 0<Q →
      |sing Q n - LiLiuRank.SignedBinFacts.sigma n|≤C*(n:ℝ)^ε/Real.sqrt Q := by
  simpa only [model_singular_eq] using true_singular_rate he
end SignedDensity
