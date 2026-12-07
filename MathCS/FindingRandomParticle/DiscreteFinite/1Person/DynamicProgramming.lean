module

public import MathCS.FindingRandomParticle.DiscreteFinite.«1Person».ProblemStatement

@[expose] public section

/-!
# Dynamic Programming Algorithm for Finding a Random Particle on `ℤ`

This file defines the backward dynamic programming algorithm that solves the 1D discrete linear
search problem for any finite distribution `D : DiscreteDist (a, b)`:

1. **State Space**: `(l, r, side)` where `[l, r] ⊆ [L, R]` (`L = min a 0`, `R = max b 0`) is the
   contiguous interval of already-inspected cells and `side ∈ {left, right}` indicates whether the
   searcher is currently at `l` or at `r`.
2. **Base & Boundary Cases**:
   * When both boundaries are reached (`l ≤ L ∧ R ≤ r`), `0` time remains.
   * When one boundary is reached (e.g. `l ≤ L`, `r < R`), no further direction changes are needed:
     the searcher sweeps straight to the remaining edge `R`.
3. **Bellman Recurrence (`dpValFuel`, `dpValState`, `dpVal`)**:
   At an interior state `(l, r, side)` at position `pos = side.pos l r`, expanding to `l - 1` costs
   `(pos - (l - 1)) · remProb(l, r) + V(l - 1, r, left)`, while expanding to `r + 1` costs
   `((r + 1) - pos) · remProb(l, r) + V(l, r + 1, right)`.
4. **Turning-Point Extraction (`dpWaypoints`, `dpTurningPoints`)**:
   Tracing the optimal Bellman actions from `(0, 0, right)` and compressing consecutive same-side
   expansions yields the exact list of zigzag waypoints `[t₁, t₂, ..., tₖ]` and strict turning
   points `[t₁, ..., tₖ₋₁]` where direction reverses.
5. **Polynomial-Time $O(n^2)$ Bottom-Up Tabular DP (`dpTableSolve`)**:
   Computes the exact same optimal expected time, waypoints, and turning points bottom-up from
   interval width `n = R - L` down to `0` in $O((R - L)^2)$ time.
-/

namespace FindingRandomParticle

/-- Which endpoint of the explored interval `[l, r]` the searcher currently occupies. -/
inductive Side : Type
  | left
  | right
  deriving DecidableEq, Repr

/-- Current integer coordinate of the searcher at state `(l, r, side)`. -/
def Side.pos (l r : ℤ) : Side → ℤ
  | .left => l
  | .right => r

/-- Number of unvisited cells in `[L, R] \ [l, r]`, used as structural recursion measure. -/
def remainingCells (L R l r : ℤ) : ℕ :=
  (l - L).toNat + (R - r).toNat

private lemma remainingCells_eq_zero_iff {L R l r : ℤ} (hl : L ≤ l) (hr : r ≤ R) :
    remainingCells L R l r = 0 ↔ l = L ∧ r = R := by
  unfold remainingCells
  omega

private lemma remainingCells_dec_left {L R l r : ℤ} (hl : L < l) (hr : r ≤ R) :
    remainingCells L R (l - 1) r + 1 = remainingCells L R l r := by
  unfold remainingCells
  omega

private lemma remainingCells_dec_right {L R l r : ℤ} (hl : L ≤ l) (hr : r < R) :
    remainingCells L R l (r + 1) + 1 = remainingCells L R l r := by
  unfold remainingCells
  omega

/-! ### 1. Exact Bellman Value Function (Computable over `ℚ`) -/

/--
Fuel-indexed Bellman DP value function `V_k(l, r, side)`: optimal remaining expected discovery time
when `[l, r]` has been searched, the searcher is at `side.pos l r`, and `k` cells remain in
`[leftBound bounds, rightBound bounds] \ [l, r]`.
-/
def dpValFuel {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℕ → ℤ → ℤ → Side → ℚ
  | 0, _, _, _ => 0
  | k + 1, l, r, side =>
    let L := leftBound bounds
    let R := rightBound bounds
    if l ≤ L ∧ R ≤ r then
      0
    else
      let pos := side.pos l r
      let Q := remProb D l r
      if l ≤ L then
        ((r + 1 - pos : ℤ) : ℚ) * Q + dpValFuel D k l (r + 1) .right
      else if R ≤ r then
        ((pos - (l - 1) : ℤ) : ℚ) * Q + dpValFuel D k (l - 1) r .left
      else
        let costL := ((pos - (l - 1) : ℤ) : ℚ) * Q + dpValFuel D k (l - 1) r .left
        let costR := ((r + 1 - pos : ℤ) : ℚ) * Q + dpValFuel D k l (r + 1) .right
        min costL costR

/-- Optimal remaining expected time from state `(l, r, side)`. -/
def dpValState {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (l r : ℤ) (side : Side) : ℚ :=
  dpValFuel D (remainingCells (leftBound bounds) (rightBound bounds) l r) l r side

/-- Optimal expected discovery time starting at `0` for distribution `D`. -/
def dpVal {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℚ :=
  dpValState D 0 0 .right

/-- Optimal action at state `(l, r, side)` with `k + 1` cells remaining: `true` means expand left
to `l - 1`, `false` means expand right to `r + 1`. -/
def dpChooseLeft {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (k : ℕ) (l r : ℤ) (side : Side) : Bool :=
  let L := leftBound bounds
  let R := rightBound bounds
  if l ≤ L then
    false
  else if R ≤ r then
    true
  else
    let pos := side.pos l r
    let Q := remProb D l r
    let costL := ((pos - (l - 1) : ℤ) : ℚ) * Q + dpValFuel D k (l - 1) r .left
    let costR := ((r + 1 - pos : ℤ) : ℚ) * Q + dpValFuel D k l (r + 1) .right
    decide (costL ≤ costR)

/-! ### 2. Optimal Walk & Zigzag Turning-Point Extraction -/

/-- Reconstruct the optimal unit-step walk from state `(l, r, side)` with fuel `k`. -/
def dpWalkFuel {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℕ → ℤ → ℤ → Side → List Step
  | 0, _, _, _ => []
  | k + 1, l, r, side =>
    let L := leftBound bounds
    let R := rightBound bounds
    if l ≤ L ∧ R ≤ r then
      []
    else
      let pos := side.pos l r
      if dpChooseLeft D k l r side then
        segmentSteps pos (l - 1) ++ dpWalkFuel D k (l - 1) r .left
      else
        segmentSteps pos (r + 1) ++ dpWalkFuel D k l (r + 1) .right

/-- Optimal unit-step search walk starting from `0` produced by dynamic programming. -/
def dpWalk {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : List Step :=
  dpWalkFuel D (remainingCells (leftBound bounds) (rightBound bounds) 0 0) 0 0 .right

/-- Sequence of elementary boundary-expansion moves `(dir, newEndpoint)` chosen by the DP. -/
def dpMovesFuel {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : ℕ → ℤ → ℤ → Side → List (Side × ℤ)
  | 0, _, _, _ => []
  | k + 1, l, r, side =>
    let L := leftBound bounds
    let R := rightBound bounds
    if l ≤ L ∧ R ≤ r then
      []
    else if dpChooseLeft D k l r side then
      (.left, l - 1) :: dpMovesFuel D k (l - 1) r .left
    else
      (.right, r + 1) :: dpMovesFuel D k l (r + 1) .right

/-- Compress consecutive moves in the same direction into extremal waypoints `[t₁, t₂, ..., tₖ]`. -/
def compressMoves : List (Side × ℤ) → List ℤ
  | [] => []
  | [(_, x)] => [x]
  | (d₁, x₁) :: (d₂, x₂) :: rest =>
    if d₁ = d₂ then
      compressMoves ((d₂, x₂) :: rest)
    else
      x₁ :: compressMoves ((d₂, x₂) :: rest)

/--
Full list of zigzag waypoints `[t₁, t₂, ..., tₖ]` starting from `0`:
the searcher walks straight `0 → t₁ → t₂ → ... → tₖ`, reversing direction at each interior point
`t₁, ..., tₖ₋₁` and terminating at the final boundary `tₖ`.
-/
def dpWaypoints {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : List ℤ :=
  compressMoves (dpMovesFuel D (remainingCells (leftBound bounds) (rightBound bounds) 0 0) 0 0 .right)

/--
Strict list of turning points `[t₁, ..., tₖ₋₁]` where the optimal zigzag strategy changes direction.
(Empty `[]` if the optimal strategy sweeps straight to one boundary without ever turning around.)
-/
def dpTurningPoints {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : List ℤ :=
  (dpWaypoints D).dropLast

/-! ### 3. Bottom-Up $O(n^2)$ Tabular DP Implementation -/

/-- Summary output of the bottom-up $O(n^2)$ tabular DP solver. -/
structure DPResult where
  optExpectedTime : ℚ
  waypoints : List ℤ
  turningPoints : List ℤ
  deriving DecidableEq, Repr

/--
Bottom-up $O((R - L)^2)$ tabular DP solver:
precomputes prefix sums of `D.prob` on `[L, R]` in $O(n)$, fills the DP table by decreasing
interval width `w = n, n - 1, ..., 0` using arrays in $O(n^2)$, and extracts the optimal expected
time, full zigzag waypoints, and strict direction-change points in $O(n)$.
-/
def dpTableSolve {bounds : ℤ × ℤ} (D : DiscreteDist bounds) : DPResult :=
  let L := leftBound bounds
  let R := rightBound bounds
  let n : ℕ := (R - L).toNat
  let m : ℕ := n + 1
  -- Prefix sums: pref[i] = ∑_{j < i} p(L + j), for i = 0..m
  let pref : Array ℚ := Id.run do
    let mut arr := Array.replicate (m + 1) (0 : ℚ)
    let mut acc : ℚ := 0
    for i in [0:m] do
      acc := acc + D.prob (L + (i : ℤ))
      arr := arr.set! (i + 1) acc
    return arr
  let totalP : ℚ := pref[m]!
  let remP (li ri : ℕ) : ℚ := totalP - (pref[ri + 1]! - pref[li]!)
  -- Flat arrays indexed by li * m + ri
  let sz := m * m
  let (valL, valR, goLeftFromL, goLeftFromR) : Array ℚ × Array ℚ × Array Bool × Array Bool := Id.run do
    let mut vL := Array.replicate sz (0 : ℚ)
    let mut vR := Array.replicate sz (0 : ℚ)
    let mut cL := Array.replicate sz false
    let mut cR := Array.replicate sz false
    -- Fill by decreasing width w = n - 1 down to 0 (width n has value 0)
    for step in [0:n] do
      let w := n - 1 - step
      for li in [0:(n - w + 1)] do
        let ri := li + w
        let idx := li * m + ri
        let q := remP li ri
        let span : ℚ := ((ri - li + 1 : ℕ) : ℚ)
        if li == 0 then
          -- Left edge reached: must sweep right
          let nextR := vR[li * m + (ri + 1)]!
          vR := vR.set! idx (q + nextR)
          vL := vL.set! idx (span * q + nextR)
          cL := cL.set! idx false
          cR := cR.set! idx false
        else if ri == n then
          -- Right edge reached: must sweep left
          let nextL := vL[(li - 1) * m + ri]!
          vL := vL.set! idx (q + nextL)
          vR := vR.set! idx (span * q + nextL)
          cL := cL.set! idx true
          cR := cR.set! idx true
        else
          let nextL := vL[(li - 1) * m + ri]!
          let nextR := vR[li * m + (ri + 1)]!
          -- From left endpoint li:
          let costLL := q + nextL
          let costLR := span * q + nextR
          if costLL ≤ costLR then
            vL := vL.set! idx costLL
            cL := cL.set! idx true
          else
            vL := vL.set! idx costLR
            cL := cL.set! idx false
          -- From right endpoint ri:
          let costRL := span * q + nextL
          let costRR := q + nextR
          if costRL ≤ costRR then
            vR := vR.set! idx costRL
            cR := cR.set! idx true
          else
            vR := vR.set! idx costRR
            cR := cR.set! idx false
    return (vL, vR, cL, cR)
  let zIdx : ℕ := (0 - L).toNat
  let opt := valR[zIdx * m + zIdx]!
  -- Reconstruct optimal elementary moves from (zIdx, zIdx, .right)
  let moves : List (Side × ℤ) := Id.run do
    let mut li := zIdx
    let mut ri := zIdx
    let mut atLeft := false
    let mut acc : List (Side × ℤ) := []
    for _ in [0:n] do
      if li == 0 && ri == n then
        break
      let idx := li * m + ri
      let chooseL := if atLeft then goLeftFromL[idx]! else goLeftFromR[idx]!
      if chooseL then
        li := li - 1
        atLeft := true
        acc := acc ++ [(.left, L + (li : ℤ))]
      else
        ri := ri + 1
        atLeft := false
        acc := acc ++ [(.right, L + (ri : ℤ))]
    return acc
  let wps := compressMoves moves
  { optExpectedTime := opt
    waypoints := wps
    turningPoints := wps.dropLast }

end FindingRandomParticle
