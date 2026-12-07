module

public import MathCS.FindingRandomParticle.DiscreteFinite.«2People».SyncRoundDP

@[expose] public section

/-!
# Asynchronous & Partial-Retreat Ray-Wave Solver (`WaveSearch`)

While `SyncRoundDP` computes the exact optimum over all **synchronized check-in at `0`** plans in
$O(n_L^2 n_R^2)$ time, certain asymmetric distributions admit strictly better **asynchronous**
check-in schedules (where one agent returns to `0` multiple times during a single excursion of the
other agent) or **partial-retreat** schedules (where an agent turns back toward `0` without
reaching `0` so the finder can intercept it away from `0`).

This file formalizes:
1. **Ray-Wave Representation (`RayWave`)**: a sequence of `(peak, retreat)` excursions
   `[(p₁, r₁), ..., (pₖ, rₖ)]` with `0 < p₁ < ... < pₖ = maxDepth` and `rₖ = 0`.
2. **Exact Trajectory Reconstruction (`waveToTraj`)**: converts a `RayWave` on the left or right
   ray into an explicit `Traj := List Action` returning to `0`.
3. **Fast $O(n^2)$ Symmetric Full-Return DP (`symFullReturnDP`)**:
   For symmetric distributions (`p(-d) = p(+d)`), computes the exact optimal symmetric check-in
   depths `[p₁, ..., pₖ]` in $O(n^2)$ time via `V(d) = min_{d < p ≤ n} (2 p · Q(d) + V(p))`.
4. **Exact Asynchronous & Partial-Retreat Wave-Pair Solver (`solveBestWavePair`)**:
   Enumerates separated-ray wave pairs (either full-return asynchronous or general partial-retreat)
   and evaluates each pair with the exact face-to-face completion-time simulator `expectedReturnTime`.
-/

open scoped BigOperators

namespace FindingRandomParticle.TwoPeople

/-- A ray-wave schedule: a sequence of `(peak, retreat)` depths `(pᵢ, retᵢ)` with `retᵢ < pᵢ`. -/
abbrev RayWave := List (ℕ × ℕ)

/-- Convert a `RayWave` into an explicit unit-step trajectory along `outDir` (`.left` or `.right`)
and `inDir` (`.right` or `.left`), starting and ending at `0`. -/
def waveToTrajAux (outDir inDir : Action) (cur : ℕ) : RayWave → Traj
  | [] => List.replicate cur inDir
  | (peak, ret) :: rest =>
    let goOut := List.replicate (peak - cur) outDir
    let goBack := List.replicate (peak - ret) inDir
    goOut ++ goBack ++ waveToTrajAux outDir inDir ret rest

/-- Left-ray trajectory (`0 → -p₁ → -ret₁ → ... → -pₖ → 0`). -/
def leftWaveToTraj (w : RayWave) : Traj :=
  waveToTrajAux Action.left Action.right 0 w

/-- Right-ray trajectory (`0 → +p₁ → +ret₁ → ... → +pₖ → 0`). -/
def rightWaveToTraj (w : RayWave) : Traj :=
  waveToTrajAux Action.right Action.left 0 w

/-! ### 1. Fast $O(n^2)$ Symmetric Full-Return DP -/

/--
Bottom-up $O(n^2)$ DP for symmetric distributions on `[-n, n]` (`p(-d) = p(+d)`):
computes the optimal symmetric check-in depths `[p₁, ..., pₖ]` (with `pₖ = n`) minimizing
`∑ᵢ 2 pᵢ · Q(pᵢ₋₁)`, where `Q(d) = ∑_{|x| > d} p(x)`.
-/
def symFullReturnDP {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (n : ℕ) : ℚ × List ℕ :=
  let m := n + 1
  -- Q[d] = remaining probability outside [-d, d]
  let remArr : Array ℚ := Id.run do
    let mut arr := Array.replicate m (0 : ℚ)
    for d in [0:m] do
      arr := arr.set! d (remProb D (-(d : ℤ)) (d : ℤ))
    return arr
  let (vals, nextP) : Array ℚ × Array ℕ := Id.run do
    let mut v := Array.replicate m (0 : ℚ)
    let mut nxt := Array.replicate m n
    for step in [0:n] do
      let d := n - 1 - step
      let q := remArr[d]!
      let mut bestVal : ℚ := 0
      let mut hasBest := false
      let mut bestP := n
      for p in [(d + 1):m] do
        let cand := ((2 * p : ℕ) : ℚ) * q + v[p]!
        if !hasBest || cand < bestVal then
          bestVal := cand
          hasBest := true
          bestP := p
      v := v.set! d bestVal
      nxt := nxt.set! d bestP
    return (v, nxt)
  let peaks : List ℕ := Id.run do
    let mut d := 0
    let mut acc : List ℕ := []
    for _ in [0:m] do
      if d ≥ n then break
      let p := nextP[d]!
      acc := acc ++ [p]
      d := p
    return acc
  (vals[0]!, peaks)

/-! ### 2. Asynchronous & Partial-Retreat Ray-Wave Generator and Exact Solver -/

/-- Generate all monotone `RayWave` schedules reaching `maxD` from current explored depth `curD`. -/
def genRayWavesAux (maxD : ℕ) (allowPartial : Bool) : ℕ → ℕ → List RayWave
  | 0, _ => [[]]
  | fuel + 1, curD =>
    if maxD ≤ curD then
      [[]]
    else
      let peaks := (List.range (maxD - curD)).map (fun i => curD + 1 + i)
      peaks.flatMap (fun p =>
        if p = maxD then
          [[(p, 0)]]
        else
          let rets := if allowPartial then List.range p else [0]
          let sub := genRayWavesAux maxD allowPartial fuel p
          rets.flatMap (fun ret => sub.map (fun tail => (p, ret) :: tail)))

/-- All valid `RayWave` schedules reaching `maxD` (`allowPartial = false` restricts to full returns
to `0`; `allowPartial = true` includes all intermediate partial retreats). -/
def genRayWaves (maxD : ℕ) (allowPartial : Bool) : List RayWave :=
  if maxD = 0 then [[]] else genRayWavesAux maxD allowPartial maxD 0

/-- Output of the exact separated-ray wave-pair solver. -/
structure WavePairResult where
  optExpectedTime : ℚ
  leftWave : RayWave
  rightWave : RayWave
  deriving DecidableEq, Repr

/--
Exact solver over all separated-ray wave pairs `(leftWave, rightWave)` using the exact
face-to-face completion-time evaluator `expectedReturnTime`.
Supports both asynchronous full-return-to-0 schedules (`allowPartial = false`) and general
partial-retreat schedules (`allowPartial = true`).
-/
def solveBestWavePair {bounds : ℤ × ℤ} (D : DiscreteDist bounds) (allowPartial : Bool) :
    WavePairResult :=
  let maxL : ℕ := (0 - leftBound bounds).toNat
  let maxR : ℕ := (rightBound bounds).toNat
  let lefts := (genRayWaves maxL allowPartial).map (fun w => (w, leftWaveToTraj w))
  let rights := (genRayWaves maxR allowPartial).map (fun w => (w, rightWaveToTraj w))
  let init : WavePairResult :=
    match lefts, rights with
    | (wL, tL) :: _, (wR, tR) :: _ =>
      { optExpectedTime := expectedReturnTime D tL tR, leftWave := wL, rightWave := wR }
    | _, _ => { optExpectedTime := 0, leftWave := [], rightWave := [] }
  lefts.foldl (fun bestL (wL, tL) =>
    rights.foldl (fun best (wR, tR) =>
      let v := expectedReturnTime D tL tR
      if v < best.optExpectedTime then
        { optExpectedTime := v, leftWave := wL, rightWave := wR }
      else
        best) bestL) init

end FindingRandomParticle.TwoPeople
