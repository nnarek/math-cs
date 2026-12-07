module

public import MathCS.FindingRandomParticle.DiscreteFinite.«2People».ProblemStatement
import all MathCS.FindingRandomParticle.DiscreteFinite.«2People».ProblemStatement

@[expose] public section

/-!
# Synchronized Check-In at `0` Dynamic Programming Solver (`SyncRoundDP`)

This file formalizes the **Synchronized Check-In Round DP** for the 2-person find-and-return-to-0
problem on any finite discrete distribution `D : DiscreteDist (a, b)`:

## Strategy Class (Synchronized Check-In Rounds)
Starting from explored interval `[l, r]` (`L ≤ l ≤ 0 ≤ r ≤ R`) with both agents at `0`:
* In each round, the agents choose new targets `(l', r')` with `L ≤ l' ≤ l`, `r ≤ r' ≤ R`
  (expanding at least one side).
* Agent 1 sweeps `0 → l' → 0` (distance `2 dL`, where `dL = -l'` if `l' < l`, else `0`) and waits
  at `0` until time `2 D` where `D = max dL dR`.
* Agent 2 sweeps `0 → r' → 0` (distance `2 dR`, where `dR = r'` if `r < r'`, else `0`) and waits
  at `0` until time `2 D`.
* Exact per-round contribution to expected return time:
  * Each newly explored left cell `x ∈ [l', l)` completes at `max (2 |x|) (2 dR)` within the round.
  * Each newly explored right cell `x ∈ (r, r']` completes at `max (2 x) (2 dL)` within the round.
  * Every still-unsearched cell outside `[l', r']` incurs delay `2 D` before the next round starts.

## Main Definitions & Theorems (Zero `sorry`, Zero Axioms)
* `roundCost` — exact expected cost increment of one synchronized round `(l, r) → (l', r')`.
* `syncPlanCost` — exact expected return time of any valid synchronized round plan.
* `syncDPVal`, `syncDPRounds` — computable backward Bellman DP and round-list extractor.
* `syncDP_le_syncPlanCost`, `syncDP_optimal` — unconditional proof that `syncDPVal D` is the exact
  minimum over all valid synchronized round plans and `syncDPRounds D` achieves it.
* `roundsToTrajs` — converts any round plan `List (ℤ × ℤ)` into explicit unit-step trajectories `(w₁, w₂)`.
* `syncDPTableSolve` — polynomial-time bottom-up $O(n^4)$ tabular DP solver.
-/

open scoped BigOperators

namespace FindingRandomParticle.TwoPeople

/-- Remaining unsearched probability mass strictly outside `[l, r]`. -/
def remProb {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r : ℤ) : ℚ :=
  ∑ x ∈ (Finset.Icc bounds.1 bounds.2).filter (fun x => x < l ∨ r < x), D.prob x

/--
Exact expected-time contribution of one synchronized round expanding `[l, r]` to `[l', r']`
(with `l' ≤ l ≤ 0 ≤ r ≤ r'`):
* `dL = -l'` if `l' < l` else `0`
* `dR = r'` if `r < r'` else `0`
* `D = max dL dR`
-/
def roundCost {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r l' r' : ℤ) : ℚ :=
  let dL : ℕ := if l' < l then (-l').toNat else 0
  let dR : ℕ := if r < r' then r'.toNat else 0
  let Dmax : ℕ := max dL dR
  let cLeft : ℚ :=
    ∑ x ∈ Finset.Ico l' l, D.prob x * ((max (2 * (-x).toNat) (2 * dR) : ℕ) : ℚ)
  let cRight : ℚ :=
    ∑ x ∈ Finset.Ioc r r', D.prob x * ((max (2 * x.toNat) (2 * dL) : ℕ) : ℚ)
  let cRem : ℚ := ((2 * Dmax : ℕ) : ℚ) * remProb D l' r'
  cLeft + cRight + cRem

/-- A synchronized round plan is a list of target pairs `(l', r')` expanding `[l, r]` to `[L, R]`. -/
def ValidSyncPlan (L R : ℤ) : ℤ → ℤ → List (ℤ × ℤ) → Prop
  | l, r, [] => l ≤ L ∧ R ≤ r
  | l, r, (l', r') :: rest =>
    L ≤ l' ∧ l' ≤ l ∧ r ≤ r' ∧ r' ≤ R ∧ (l' < l ∨ r < r') ∧ ValidSyncPlan L R l' r' rest

/-- Exact expected return time of a synchronized round plan starting from `[l, r]`. -/
def syncPlanCost {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℤ → ℤ → List (ℤ × ℤ) → ℚ
  | _, _, [] => 0
  | l, r, (l', r') :: rest => roundCost D l r l' r' + syncPlanCost D l' r' rest

/-- Number of unvisited cells in `[L, R] \ [l, r]`, used as structural recursion fuel. -/
def remCells (L R l r : ℤ) : ℕ := (l - L).toNat + (R - r).toNat

/-- Candidate next intervals `(l', r')` strictly expanding `[l, r]` inside `[L, R]`. -/
def nextRounds (L R l r : ℤ) : List (ℤ × ℤ) :=
  let ls := (List.range ((l - L).toNat + 1)).map (fun i => L + (i : ℤ))
  let rs := (List.range ((R - r).toNat + 1)).map (fun j => r + (j : ℤ))
  (ls.flatMap (fun l' => rs.map (fun r' => (l', r')))).filter (fun p => decide (p.1 < l ∨ r < p.2))

private lemma mem_nextRounds_iff {L R l r l' r' : ℤ} (hLl : L ≤ l) (hrR : r ≤ R) :
    (l', r') ∈ nextRounds L R l r ↔
      L ≤ l' ∧ l' ≤ l ∧ r ≤ r' ∧ r' ≤ R ∧ (l' < l ∨ r < r') := by
  unfold nextRounds
  simp [List.mem_filter, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, hexp⟩
    exact ⟨by omega, by omega, by omega, by omega, hexp⟩
  · rintro ⟨h1, h2, h3, h4, hexp⟩
    exact ⟨⟨(l' - L).toNat, by omega, (r' - r).toNat, by omega, by omega, by omega⟩, hexp⟩

/-- Fuel-indexed backward Bellman DP returning `(optimalCost, optimalRounds)` from `[l, r]`. -/
def syncDPFuel {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℕ → ℤ → ℤ → ℚ × List (ℤ × ℤ)
  | 0, _, _ => (0, [])
  | k + 1, l, r =>
    let L := leftBound bounds
    let R := rightBound bounds
    if l ≤ L ∧ R ≤ r then
      (0, [])
    else
      let cands := nextRounds L R l r
      match cands with
      | [] => (0, [])
      | p0 :: ps =>
        let eval (p : ℤ × ℤ) : ℚ × List (ℤ × ℤ) :=
          let sub := syncDPFuel D k p.1 p.2
          (roundCost D l r p.1 p.2 + sub.1, p :: sub.2)
        ps.foldl (fun best p =>
          let cur := eval p
          if cur.1 < best.1 then cur else best) (eval p0)

/-- Optimal expected return time over all synchronized check-in plans for `D`. -/
def syncDPVal {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℚ :=
  (syncDPFuel D (remCells (leftBound bounds) (rightBound bounds) 0 0) 0 0).1

/-- Optimal list of synchronized check-in rounds `[(l₁, r₁), ..., (lₖ, rₖ)]` for `D`. -/
def syncDPRounds {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : List (ℤ × ℤ) :=
  (syncDPFuel D (remCells (leftBound bounds) (rightBound bounds) 0 0) 0 0).2

/-! ### Exact Optimality Proof Over All Synchronized Check-In Plans (Zero `sorry`) -/

private lemma foldl_min_le {α : Type} (f : α → ℚ × List (ℤ × ℤ)) (init : ℚ × List (ℤ × ℤ))
    (l : List α) :
    (l.foldl (fun best p => let cur := f p; if cur.1 < best.1 then cur else best) init).1 ≤ init.1 ∧
    ∀ p ∈ l, (l.foldl (fun best q => let cur := f q; if cur.1 < best.1 then cur else best) init).1 ≤ (f p).1 := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    set step := if (f a).1 < init.1 then f a else init
    have hstep1 : step.1 ≤ init.1 := by
      dsimp [step]; split_ifs with h <;> linarith
    have hstep2 : step.1 ≤ (f a).1 := by
      dsimp [step]; split_ifs with h <;> linarith
    rcases ih step with ⟨h1, h2⟩
    refine ⟨le_trans h1 hstep1, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact le_trans h1 hstep2
    · exact h2 p hmem

private lemma foldl_min_mem {α : Type} (f : α → ℚ × List (ℤ × ℤ)) (init : ℚ × List (ℤ × ℤ))
    (l : List α) :
    let res := l.foldl (fun best p => let cur := f p; if cur.1 < best.1 then cur else best) init
    res = init ∨ ∃ p ∈ l, res = f p := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    set step := if (f a).1 < init.1 then f a else init
    rcases ih step with h | ⟨p, hp, hres⟩
    · by_cases hc : (f a).1 < init.1
      · right; exact ⟨a, by simp, by simpa [step, hc] using h⟩
      · left; simpa [step, hc] using h
    · right; exact ⟨p, List.mem_cons_of_mem a hp, hres⟩

private lemma syncDPFuel_le_of_valid {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (k : ℕ) :
    ∀ (l r : ℤ) (plan : List (ℤ × ℤ)),
      leftBound bounds ≤ l → r ≤ rightBound bounds →
      remCells (leftBound bounds) (rightBound bounds) l r ≤ k →
      ValidSyncPlan (leftBound bounds) (rightBound bounds) l r plan →
      (syncDPFuel D k l r).1 ≤ syncPlanCost D l r plan := by
  induction k with
  | zero =>
    intro l r plan hLl hrR hk hval
    have hLR : l ≤ leftBound bounds ∧ rightBound bounds ≤ r := by
      unfold remCells at hk; omega
    cases plan with
    | nil => simp [syncDPFuel, syncPlanCost]
    | cons p rest =>
      rcases p with ⟨l', r'⟩
      rcases hval with ⟨_, _, _, _, hexp, _⟩
      omega
  | succ k' ih =>
    intro l r plan hLl hrR hk hval
    by_cases hdone : l ≤ leftBound bounds ∧ rightBound bounds ≤ r
    · cases plan with
      | nil => simp [syncDPFuel, hdone, syncPlanCost]
      | cons p rest =>
        rcases p with ⟨l', r'⟩
        rcases hval with ⟨_, _, _, _, hexp, _⟩
        omega
    · cases plan with
      | nil =>
        exfalso; exact hdone hval
      | cons p rest =>
        rcases p with ⟨l', r'⟩
        rcases hval with ⟨h1, h2, h3, h4, hexp, hrest⟩
        have hmem : (l', r') ∈ nextRounds (leftBound bounds) (rightBound bounds) l r :=
          (mem_nextRounds_iff hLl hrR).mpr ⟨h1, h2, h3, h4, hexp⟩
        have hk' : remCells (leftBound bounds) (rightBound bounds) l' r' ≤ k' := by
          unfold remCells at hk ⊢; omega
        have hih := ih l' r' rest h1 h4 hk' hrest
        simp only [syncDPFuel, hdone, ↓reduceIte, syncPlanCost]
        cases hc : nextRounds (leftBound bounds) (rightBound bounds) l r with
        | nil => rw [hc] at hmem; simp at hmem
        | cons p0 ps =>
          rw [hc] at hmem
          have hfold := foldl_min_le
            (fun q : ℤ × ℤ => (roundCost D l r q.1 q.2 + (syncDPFuel D k' q.1 q.2).1,
              q :: (syncDPFuel D k' q.1 q.2).2))
            (roundCost D l r p0.1 p0.2 + (syncDPFuel D k' p0.1 p0.2).1,
              p0 :: (syncDPFuel D k' p0.1 p0.2).2) ps
          have hsum : roundCost D l r l' r' + (syncDPFuel D k' l' r').1 ≤
              roundCost D l r l' r' + syncPlanCost D l' r' rest := add_le_add le_rfl hih
          rcases List.mem_cons.mp hmem with rfl | hps
          · exact le_trans hfold.1 hsum
          · exact le_trans (hfold.2 (l', r') hps) hsum

lemma syncDPFuel_valid_and_exact {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (k : ℕ) :
    ∀ (l r : ℤ),
      leftBound bounds ≤ l → r ≤ rightBound bounds →
      remCells (leftBound bounds) (rightBound bounds) l r ≤ k →
      ValidSyncPlan (leftBound bounds) (rightBound bounds) l r (syncDPFuel D k l r).2 ∧
      syncPlanCost D l r (syncDPFuel D k l r).2 = (syncDPFuel D k l r).1 := by
  induction k with
  | zero =>
    intro l r hLl hrR hk
    have hLR : l ≤ leftBound bounds ∧ rightBound bounds ≤ r := by
      unfold remCells at hk; omega
    simp [syncDPFuel, ValidSyncPlan, syncPlanCost, hLR]
  | succ k' ih =>
    intro l r hLl hrR hk
    by_cases hdone : l ≤ leftBound bounds ∧ rightBound bounds ≤ r
    · simp [syncDPFuel, hdone, ValidSyncPlan, syncPlanCost]
    · simp only [syncDPFuel, hdone, ↓reduceIte]
      have hne : ∃ p, p ∈ nextRounds (leftBound bounds) (rightBound bounds) l r := by
        by_cases hl : leftBound bounds < l
        · exact ⟨(l - 1, r), (mem_nextRounds_iff hLl hrR).mpr ⟨by omega, by omega, le_rfl, hrR, Or.inl (by omega)⟩⟩
        · have hr : r < rightBound bounds := by omega
          exact ⟨(l, r + 1), (mem_nextRounds_iff hLl hrR).mpr ⟨hLl, le_rfl, by omega, by omega, Or.inr (by omega)⟩⟩
      cases hc : nextRounds (leftBound bounds) (rightBound bounds) l r with
      | nil => rw [hc] at hne; simp at hne
      | cons p0 ps =>
        set f : ℤ × ℤ → ℚ × List (ℤ × ℤ) := fun q =>
          (roundCost D l r q.1 q.2 + (syncDPFuel D k' q.1 q.2).1, q :: (syncDPFuel D k' q.1 q.2).2)
        have hpick := foldl_min_mem f (f p0) ps
        have hex : ∃ p ∈ p0 :: ps,
            ps.foldl (fun best q => let cur := f q; if cur.1 < best.1 then cur else best) (f p0) = f p := by
          rcases hpick with h0 | ⟨p, hp, hres⟩
          · exact ⟨p0, by simp, h0⟩
          · exact ⟨p, List.mem_cons_of_mem p0 hp, hres⟩
        rcases hex with ⟨⟨l', r'⟩, hmem, heq⟩
        rw [← hc] at hmem
        rcases (mem_nextRounds_iff hLl hrR).mp hmem with ⟨h1, h2, h3, h4, hexp⟩
        have hk' : remCells (leftBound bounds) (rightBound bounds) l' r' ≤ k' := by
          unfold remCells at hk ⊢; omega
        rcases ih l' r' h1 h4 hk' with ⟨hval', hcost'⟩
        have key : ∀ res : ℚ × List (ℤ × ℤ), res = f (l', r') →
            ValidSyncPlan (leftBound bounds) (rightBound bounds) l r res.2 ∧
            syncPlanCost D l r res.2 = res.1 := by
          rintro res rfl
          refine ⟨⟨h1, h2, h3, h4, hexp, hval'⟩, ?_⟩
          simp only [f, syncPlanCost, hcost']
        exact key _ heq

/-- **Exact Optimality Theorem Over All Synchronized Check-In Plans**:
`syncDPRounds D` is a valid synchronized plan achieving `syncDPVal D`, and no valid synchronized
plan has strictly smaller expected return time. -/
theorem syncDP_optimal {bounds : ℤ × ℤ} (D : DiscreteDist bounds) :
    ValidSyncPlan (leftBound bounds) (rightBound bounds) 0 0 (syncDPRounds D) ∧
    syncPlanCost D 0 0 (syncDPRounds D) = syncDPVal D ∧
    ∀ plan : List (ℤ × ℤ),
      ValidSyncPlan (leftBound bounds) (rightBound bounds) 0 0 plan →
      syncDPVal D ≤ syncPlanCost D 0 0 plan := by
  have h1 := syncDPFuel_valid_and_exact D
    (remCells (leftBound bounds) (rightBound bounds) 0 0) 0 0
    (leftBound_le_zero bounds) (zero_le_rightBound bounds) le_rfl
  refine ⟨h1.1, h1.2, ?_⟩
  intro plan hval
  exact syncDPFuel_le_of_valid D _ 0 0 plan
    (leftBound_le_zero bounds) (zero_le_rightBound bounds) le_rfl hval

/-! ### Converting Synchronized Rounds to Explicit Unit-Step Trajectories -/

/-- Build explicit `(w₁, w₂)` unit-step trajectories from a synchronized round list. -/
def roundsToTrajsAux (l r : ℤ) : List (ℤ × ℤ) → Traj × Traj
  | [] => ([], [])
  | (l', r') :: rest =>
    let dL : ℕ := if l' < l then (-l').toNat else 0
    let dR : ℕ := if r < r' then r'.toNat else 0
    let Dmax : ℕ := max dL dR
    let seg1 : Traj :=
      List.replicate dL Action.left ++ List.replicate dL Action.right ++
      List.replicate (2 * Dmax - 2 * dL) Action.stay
    let seg2 : Traj :=
      List.replicate dR Action.right ++ List.replicate dR Action.left ++
      List.replicate (2 * Dmax - 2 * dR) Action.stay
    let (rest1, rest2) := roundsToTrajsAux l' r' rest
    (seg1 ++ rest1, seg2 ++ rest2)

/-- Explicit nominal trajectories `(w₁, w₂)` for a synchronized round plan starting from `0`. -/
def roundsToTrajs (rounds : List (ℤ × ℤ)) : Traj × Traj :=
  roundsToTrajsAux 0 0 rounds

/-! ### Polynomial-Time Bottom-Up $O(n^4)$ Tabular DP Solver -/

/-- Output of the bottom-up synchronized check-in tabular DP solver. -/
structure SyncDPResult where
  optExpectedTime : ℚ
  rounds : List (ℤ × ℤ)
  deriving DecidableEq, Repr

/--
Bottom-up $O(n_L^2 n_R^2)$ tabular DP solver for synchronized check-in plans on `[L, R]`:
fills states `(l, r) ∈ [L, 0] × [0, R]` in order of decreasing `l` and increasing `r`.
-/
def syncDPTableSolve {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : SyncDPResult :=
  let L := leftBound bounds
  let R := rightBound bounds
  let nL : ℕ := (0 - L).toNat
  let nR : ℕ := R.toNat
  let mL : ℕ := nL + 1
  let mR : ℕ := nR + 1
  let sz := mL * mR
  -- Index (li, ri) represents l = L + li (so li = 0 is L, li = nL is 0) and r = ri (ri = 0 is 0, ri = nR is R).
  let (vals, nextL, nextR) : Array ℚ × Array ℕ × Array ℕ := Id.run do
    let mut v := Array.replicate sz (0 : ℚ)
    let mut nLArr := Array.replicate sz 0
    let mut nRArr := Array.replicate sz 0
    -- Fill li = 0..nL (increasing li means l moving from L toward 0)
    -- and ri = nR down to 0 (decreasing ri means r moving from R toward 0).
    for li in [0:mL] do
      for rStep in [0:mR] do
        let ri := nR - rStep
        if li == 0 && ri == nR then
          continue
        let l : ℤ := L + (li : ℤ)
        let r : ℤ := (ri : ℤ)
        let mut bestVal : ℚ := 0
        let mut hasBest := false
        let mut bestLi := li
        let mut bestRi := ri
        for li' in [0:(li + 1)] do
          for ri' in [ri:mR] do
            if li' == li && ri' == ri then
              continue
            let l' : ℤ := L + (li' : ℤ)
            let r' : ℤ := (ri' : ℤ)
            let cand := roundCost D l r l' r' + v[li' * mR + ri']!
            if !hasBest || cand < bestVal then
              bestVal := cand
              hasBest := true
              bestLi := li'
              bestRi := ri'
        let idx := li * mR + ri
        v := v.set! idx bestVal
        nLArr := nLArr.set! idx bestLi
        nRArr := nRArr.set! idx bestRi
    return (v, nLArr, nRArr)
  let startIdx := nL * mR + 0
  let opt := vals[startIdx]!
  let rounds : List (ℤ × ℤ) := Id.run do
    let mut li := nL
    let mut ri := 0
    let mut acc : List (ℤ × ℤ) := []
    for _ in [0:(nL + nR + 1)] do
      if li == 0 && ri == nR then
        break
      let idx := li * mR + ri
      let li' := nextL[idx]!
      let ri' := nextR[idx]!
      acc := acc ++ [(L + (li' : ℤ), (ri' : ℤ))]
      li := li'
      ri := ri'
    return acc
  { optExpectedTime := opt, rounds := rounds }

end FindingRandomParticle.TwoPeople
