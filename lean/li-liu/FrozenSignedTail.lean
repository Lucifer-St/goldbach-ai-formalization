import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.WithDensity
import SignedTailBridge

/- The original is the exact statement at 9f6ccbb52; the sufficient input
is the Li–Liu first-scale identity and an arithmetic lower bound on one bin. -/
namespace FrozenSignedTail

def original : Prop := (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    let spectralSum : (N : ℕ) → HilbertBasis ℕ ℂ (H N) → (ℕ → ℝ) →
        H N → (ℝ → ℝ) → ℝ → Prop :=
      fun N basis mu v g z => HasSum (fun j => g (mu j) * ‖inner ℂ (basis j) v‖ ^ 2) z
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let width : ℕ → ℝ := fun l => 1 / (16 * (l : ℝ))
    let bump : (l : ℕ) → Fin (2 * l) → ℝ → ℝ := fun l i u =>
      let w := width l
      let a : ℝ := 3 / 8 + (i.val : ℝ) * w
      (rho ((u - a) / w) + rho ((1 - u - a) / w)) / Real.sqrt (2 * w * mass)
    let test : (l : ℕ) → (Fin (2 * l) → ℝ) → ℝ → ℝ := fun l a u =>
      ∑ i : Fin (2 * l), a i * bump l i u
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
          spectrum N basis mu ∧
          let l := k N
          let t : ℝ := sigma N / (4 * U l)
          rankAtLeast mu l t →
            ∃ (a : Fin (2 * l) → ℝ) (v : H N) (z : ℝ),
              (∑ i, a i ^ 2) = 1 ∧ riesz N (test l a) v ∧
              spectralSum N basis mu v (fun x => max (x - t) 0 - max (-x) 0) z ∧
              z ≤ sigma N / 8)

def sufficient : Prop := (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
      fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
        Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
        Multipliable (euler N (s + star z)) ∧
        (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
          χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
        (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
          MeasureTheory.Integrable (evalIntegrand N v z)) ∧
        ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
    let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
      fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
          Summable (fun j => mu j ^ 2) ∧
          (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
    let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
    let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
      Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
        (fun τ : ℝ =>
          let u := Real.exp (-τ) / N
          (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
    let spectralSum : (N : ℕ) → HilbertBasis ℕ ℂ (H N) → (ℕ → ℝ) →
        H N → (ℝ → ℝ) → ℝ → Prop :=
      fun N basis mu v g z => HasSum (fun j => g (mu j) * ‖inner ℂ (basis j) v‖ ^ 2) z
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let width : ℕ → ℝ := fun l => 1 / (16 * (l : ℝ))
    let bump : (l : ℕ) → Fin (2 * l) → ℝ → ℝ := fun l i u =>
      let w := width l
      let a : ℝ := 3 / 8 + (i.val : ℝ) * w
      (rho ((u - a) / w) + rho ((1 - u - a) / w)) / Real.sqrt (2 * w * mass)
    let test : (l : ℕ) → (Fin (2 * l) → ℝ) → ℝ → ℝ := fun l a u =>
      ∑ i : Fin (2 * l), a i * bump l i u
    Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → ∃ (T : H N →L[ℂ] H N) (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => mu j ^ 2) ∧ (∀ j, T (basis j) = (mu j:ℂ) • basis j) ∧
        let l := k N
        let t := sigma N / (4 * U l)
        let G := fun i : Fin (2*l) =>
          (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => m.Coprime N),
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m) *
                (bump l i ((m:ℝ)/N))^2) / N
        0≤t ∧ (rankAtLeast mu l t → ∃ (i : Fin (2*l)) (v : H N),
          riesz N (bump l i) v ∧ (inner ℂ v (T v)).re=sigma N-G i ∧ 7*sigma N/8≤G i))

theorem of_one_arithmetic_bin : sufficient → original := by
  classical
  let alpha : ℕ → ℝ := fun N => 1 / Real.log N
  let beta : ℝ := 1 / 8
  let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
  let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
    Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
  let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
    MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun τ => ENNReal.ofReal (hardyWeight N τ))
  let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
  let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
    fun N v s τ => v τ * Complex.exp (s * τ)
  let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
    (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
  let twin : ℕ → ℝ := fun p =>
    if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
  let localGRH : ℕ → Prop := fun N =>
    ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
  let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
    if 0 < n ∧ Nat.Coprime n N then
      (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
  let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
    if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
  let gammaRatio : ℂ → ℂ := fun s =>
    Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
  let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
    fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
  let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
    let w := s + star z
    let P := (2 / (N.totient : ℂ)) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
        logDeriv N χ s * star (logDeriv N χ z)
    let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
      (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
    (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
  let realizes : (N : ℕ) → [NeZero N] → (H N →L[ℂ] H N) → Prop :=
    fun N _ T => ∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
      Summable (fun n => ‖diagonal N (s + star z) n‖) ∧
      Multipliable (euler N (s + star z)) ∧
      (∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
        χ.LFunction (1 / 2 + s) ≠ 0 ∧ χ.LFunction (1 / 2 + z) ≠ 0) ∧
      (∀ v : H N, MeasureTheory.Integrable (evalIntegrand N v s) ∧
        MeasureTheory.Integrable (evalIntegrand N v z)) ∧
      ∃ k : H N, (∀ v : H N, eval N v z = inner ℂ k v) ∧ eval N (T k) s = kernel N s z
  let spectrum : (N : ℕ) → [NeZero N] → (HilbertBasis ℕ ℂ (H N)) → (ℕ → ℝ) → Prop :=
    fun N _ basis mu => ∃ T : H N →L[ℂ] H N,
      realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => mu j ^ 2) ∧
        (∀ j, T (basis j) = (↑(mu j) : ℂ) • basis j)
  let D : (ℝ → ℝ) → ℝ → ℝ := fun f u => f u / 2 - u * deriv f u
  let riesz : (N : ℕ) → (ℝ → ℝ) → H N → Prop := fun N f v =>
    Filter.EventuallyEq (MeasureTheory.ae (measure N)) (fun τ : ℝ => v τ)
      (fun τ : ℝ =>
        let u := Real.exp (-τ) / N
        (↑(Real.sqrt u * D f u / (Real.sqrt (2 * Real.pi) * hardyWeight N τ)) : ℂ))
  let spectralSum : (N : ℕ) → HilbertBasis ℕ ℂ (H N) → (ℕ → ℝ) →
      H N → (ℝ → ℝ) → ℝ → Prop :=
    fun N basis mu v g z => HasSum (fun j => g (mu j) * ‖inner ℂ (basis j) v‖ ^ 2) z
  let rho : ℝ → ℝ := fun u =>
    if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
  let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
  let mass : ℝ := ∫ u : ℝ, rho u ^ 2
  let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
  let U : ℕ → ℝ := fun l =>
    Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
  let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
    ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
  let width : ℕ → ℝ := fun l => 1 / (16 * (l : ℝ))
  let bump : (l : ℕ) → Fin (2 * l) → ℝ → ℝ := fun l i u =>
    let w := width l
    let a : ℝ := 3 / 8 + (i.val : ℝ) * w
    (rho ((u - a) / w) + rho ((1 - u - a) / w)) / Real.sqrt (2 * w * mass)
  let test : (l : ℕ) → (Fin (2 * l) → ℝ) → ℝ → ℝ := fun l a u =>
    ∑ i : Fin (2 * l), a i * bump l i u
  change (Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → ∃ (T : H N →L[ℂ] H N) (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
        realizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => mu j ^ 2) ∧ (∀ j, T (basis j) = (mu j:ℂ) • basis j) ∧
        let l := k N
        let t := sigma N / (4 * U l)
        let G := fun i : Fin (2*l) =>
          (∑ m ∈ (Finset.Ico 1 N).filter (fun m : ℕ => m.Coprime N),
              ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m) *
                (bump l i ((m:ℝ)/N))^2) / N
        0≤t ∧ (rankAtLeast mu l t → ∃ (i : Fin (2*l)) (v : H N),
          riesz N (bump l i) v ∧ (inner ℂ v (T v)).re=sigma N-G i ∧ 7*sigma N/8≤G i)) → (Multipliable twin ∧ 0 < mass ∧ ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N → Real.exp 10 < (N : ℝ) →
        localGRH N → ∃ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ),
          spectrum N basis mu ∧
          let l := k N
          let t : ℝ := sigma N / (4 * U l)
          rankAtLeast mu l t →
            ∃ (a : Fin (2 * l) → ℝ) (v : H N) (z : ℝ),
              (∑ i, a i ^ 2) = 1 ∧ riesz N (test l a) v ∧
              spectralSum N basis mu v (fun x => max (x - t) 0 - max (-x) 0) z ∧
              z ≤ sigma N / 8)
  rintro ⟨htwin,hmass,N₀,allN⟩
  refine ⟨htwin,hmass,N₀,?_⟩
  intro N inst hN even big grh
  obtain ⟨T,e,mu,realizesT,compact,sym,sm,diag,ht,hit⟩ := allN N hN even big grh
  refine ⟨e,mu,⟨T,realizesT,compact,sym,sm,diag⟩,?_⟩
  dsimp only
  intro high
  obtain ⟨i,v,rv,eq,paid⟩ := hit high
  obtain ⟨z,series,small⟩ := LiLiuRank.SignedTail.enough_one_bin ht T sym e mu diag v eq paid
  let a : Fin (2*k N) → ℝ := Pi.single i 1
  have unit : (∑ j, a j^2)=1 := by simp [a,Pi.single_apply]
  have same : test (k N) a=bump (k N) i := by
    funext u
    simp [test,a,Pi.single_apply,ite_mul]
  exact ⟨a,v,z,unit,same.symm ▸ rv,series,small⟩

#print axioms of_one_arithmetic_bin
end FrozenSignedTail
