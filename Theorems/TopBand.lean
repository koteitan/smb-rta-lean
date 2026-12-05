import Theorems.OffDrop

/-!
# Before `t0`: no run in the air above the block's top reaches the block's right end

Item 1-1-c-7-8-10 (round 42). Until round 41 the field `RoomJoin.RoomRun.topEnd` said: at the end of frame `t0 − 1` he stands on the block's top, or he is in a
jump from it above the top. This file has what replaces it: a check on the ROM of the vertical states in the air (`airRunB`), and the argument (`offTop_of_runs`)
that gives the stand on the block's top and the frames after it above the top (the condition of the old field `offTop`, from which
`RoomJoin.RoomRun.topEnd_of_offTop` gives `topEnd`) from facts of single frames.

A vertical state is *above* (`aa`) when he is in the air higher than the top's height `yT`, and *low* (`Low`) when he is neither above nor standing at the height
`yT`. The facts, which `RoomJoin.RoomRun` takes as fields:

* (b) a frame from a low state left of `PB` to a low state ends left of `PB`;
* (c) a frame from a state above, or from a stand at `yT`, to a low state ends left of `PB`;
* (d) every frame ends at a height of at most `yF` (the floor's);
* (e) every stand is on a whole row from `rmin` on;
* (f) a frame that starts in a jump from a height other than `yF` and `yT` that is one of the heights `So` moves at most `vS` to the right (until round 47
  every such height; since round 48 the check takes the set `So`, page `1-1/c-7-8-14-TakeRows.md`).

Since round 43 (page `1-1/c-7-8-11-WallClimb.md`) `RoomJoin.RoomRun` asks (b) to (e) only on the frames before `C + goalF + aboveF`: (d) and (e) are false on
later frames of real runs that climb the left wall by jumps from its stands. The theorems that use them take `t0 < C + goalF + aboveF`, so every frame before `t0` is
such a frame, and with a later `t0` the entry's bound needs none of them. (f) is the theorem `RoomJoin.RoomRun.slowJump_of`, from the one-frame field `fastTake`.
Since round 44 (page `1-1/c-7-8-12-HighStand.md`) (e) is the theorem `RoomJoin.RoomRun.standLow_of`: (e) is false on the frames before `C + goalF + aboveF` of real
runs that jump from the block's top to the left wall, so the field `standLow` asks it only on the frames before `C + wallW`, and the field `highLeft` puts a higher
stand left of the block's left column, too far from the block's right end for `t0 < C + goalF + aboveF`.
Since round 46 (page `1-1/c-7-8-13-FloorLand.md`) (d) is a theorem with no field (`RoomJoin.RoomRun.floorHigh_of`): `floor_of_runs` follows the vertical page with
the height, the closure does not keep a fall into the floor's row (`inWin`: such a frame lands), and the check asks `floorOKP` (the page 1 after the routine, a fall at
most into the floor's row, the landing at `yC` or lower) and `jumpPageOK`; `offTop_of_runs` asks that a frame that stays in the air is no such fall. The field
`highLeft` of (e) is replaced by the one-frame field `highLand` (a landing from the air at `yC` or lower).
Since round 48 (page `1-1/c-7-8-14-TakeRows.md`) `inc` takes the set `So` of the jumps' origins that (f) bounds: the check needs the slow bound only from some
heights (`RoomJoin.slowOf`: one row above the top and one row below it), so the field behind (f) is asked only at the takeoffs from them.

By (b) and (c) every low frame is left of `PB` (`low_of_steps`). Then: if frame `t0 − 1` is above, the frames before it back to the last frame that is not above
are above. If that frame is a stand at `yT`, this is the old `offTop`. Otherwise it is low, left of `PB`, and the frames above after it are a run in the air: the
check follows such runs (`Ctr`) on every sequence of `step` (with A or not) from the states that start them: the takeoffs from every whole row of (e) for every stored speed,
the falls off a stand on such a row (no vertical speed, a fall force of `F`, any fraction), and the states at first control (`entries`). It adds up how far right
each frame can take him (`inc`: `vS` by (f), `vF` else) and asks that with one frame more he stays short of `goal`. The check is the closure of the entries under the
next frame (`closeR`, proved: `closeR_spec`), so it holds for every sequence, however long.

There is no game data in this file. Page: `1-1/c-7-8-10-TopBand.md`.
-/

namespace Smbrta.TopBand

open Jump (VS)

/-- in the air above the height `yT` -/
def aa (yT : Nat) (s : VS) : Bool := s.st != 0 && decide (s.y.toNat < yT)

/-- neither in the air above `yT` nor standing at `yT` -/
def Low (yT : Nat) (s : VS) : Prop := ¬(s.st ≠ 0 ∧ s.y.toNat < yT) ∧ ¬(s.st = 0 ∧ s.y.toNat = yT)

/-- the counters of a state in the air: `b` how far right he can be from the last low frame (or from first control), `f` after a stand at `yT` with every frame
since above -/
structure Ctr where
  b : Option Int
  f : Bool
  deriving DecidableEq, Hashable, Repr

/-- no counter: a stand -/
def Ctr.zero : Ctr := ⟨none, false⟩

/-- how far right one frame from the state `s` can take him: `vS` in a jump from a height other than `yF` and `yT` that is one of the heights `So`, `vF` else.
Until round 47 every such height (round 48, page `1-1/c-7-8-14-TakeRows.md`: the check needs the slow bound only from some heights) -/
def inc (yT yF : Nat) (So : List Nat) (vS vF : Int) (s : VS) : Int :=
  if s.st = 1 ∧ s.origin.toNat ≠ yF ∧ s.origin.toNat ≠ yT ∧ s.origin.toNat ∈ So then vS else vF

/-- the counters of a state `t` one frame after a state `s` in the air with the counters `c` -/
def cnt (yT yF : Nat) (So : List Nat) (vS vF : Int) (c : Ctr) (s t : VS) : Ctr :=
  if t.st = 0 then Ctr.zero
  else if aa yT t = true then ⟨c.b.map (· + inc yT yF So vS vF s), c.f⟩
  else ⟨some 0, false⟩

/-- the counters of a state `t` one frame after a stand at the height `y` -/
def c0y (yT y : Nat) (vF : Int) (t : VS) : Ctr :=
  if t.st = 0 then Ctr.zero
  else if aa yT t = true then (if y = yT then ⟨none, true⟩ else ⟨some vF, false⟩)
  else ⟨some 0, false⟩

/-- the counters at first control -/
def cstart : Ctr := ⟨some 0, false⟩

/-- the counters of a state above within the bounds: after a stand at `yT`, or with one frame more short of `goal` from a low frame left of `PB` -/
def okC (yT : Nat) (PB goal vF : Int) (q : VS × Ctr) : Bool :=
  !aa yT q.1 || q.2.f || match q.2.b with
    | some D => decide (PB + D + vF ≤ goal)
    | none => false

/-- a fall into the floor's row, from the height `yF` to `yL`: the real frame lands there (`RoomJoin.RoomRun.InRoom.landW`), so it is no state in the air (round 46) -/
def inWin (yF yL : Nat) (s : VS) : Bool := Jump.falling s && decide (yF ≤ s.y.toNat) && decide (s.y.toNat ≤ yL)

/-- the next pairs: `step` with A or not, kept when the height is at most `yF`. Since round 46 (page `1-1/c-7-8-13-FloorLand.md`) not kept when it falls into the floor's
row up to `yL` (`inWin`): such a frame lands -/
def nextP (step : VS → Bool → VS) (yT yF yL : Nat) (So : List Nat) (vS vF : Int) (q : VS × Ctr) : List (VS × Ctr) :=
  ([true, false].filter fun a => decide ((step q.1 a).y.toNat ≤ yF) && !inWin yF yL (step q.1 a)).map fun a =>
    (step q.1 a, cnt yT yF So vS vF q.2 q.1 (step q.1 a))

/-- the fall off a stand on the whole row `r`: no vertical speed, the fall force `f` (and the jump force put to it), the fraction `d`, A `p` -/
def walk (r : Nat) (f d : UInt8) (p : Bool) : VS :=
  { y := (16 * r).toUInt8, mf := 0, vy := 0, dummy := d, vf := f, vfd := f, origin := (16 * r).toUInt8, st := 2, prevA := p }

/-- the states that start a run in the air, with their counters: the states at first control `L0`, the takeoffs `off` from every whole row from `rmin` on, at most
`yF`, for every stored speed, the falls off a stand on every such row with a fall force of `F` and any fraction -/
def entries (off : UInt8 → UInt8 → VS) (F : List UInt8) (L0 : List VS) (yT yF rmin : Nat) (vF : Int) : List (VS × Ctr) :=
  (L0.map fun s => (s, cstart)) ++
    ((List.range 16).filter fun r => decide (rmin ≤ r) && decide (16 * r ≤ yF)).flatMap fun r =>
      ((List.range 256).map fun v => (off (16 * r).toUInt8 v.toUInt8, c0y yT (16 * r) vF (off (16 * r).toUInt8 v.toUInt8))) ++
        F.flatMap fun f => (List.range 256).flatMap fun d => [true, false].map fun p =>
          (walk r f d.toUInt8 p, c0y yT (16 * r) vF (walk r f d.toUInt8 p))

/-! ## The closure, proved -/

/-- the pairs of a list not yet in `H` go into `H` and into `G` (one `HashSet` used once: inserted in place) -/
def addNew (H : Std.HashSet (VS × Ctr)) (G : List (VS × Ctr)) : List (VS × Ctr) → Std.HashSet (VS × Ctr) × List (VS × Ctr)
  | [] => (H, G)
  | t :: ts => if H.contains t then addNew H G ts else addNew (H.insert t) (t :: G) ts

/-- **The closure of a list under `nx`**, layer by layer: `H` the pairs seen, `F` the last layer's new pairs, `acc` all pairs seen; `some acc` when a layer adds
nothing within `fuel` layers -/
def closeR (nx : VS × Ctr → List (VS × Ctr)) : Nat → Std.HashSet (VS × Ctr) → List (VS × Ctr) → List (VS × Ctr) → Option (List (VS × Ctr))
  | 0, _, F, acc => if F.isEmpty then some acc else none
  | fuel + 1, H, F, acc =>
    if F.isEmpty then some acc else
      match addNew H [] (F.flatMap nx) with
      | (H', G) => closeR nx fuel H' G (G ++ acc)

/-- (round 44, page `1-1/c-7-8-12-HighStand.md`) **The floor's height on a pair**: the state is at most at the height `yF`, and each next frame (`step`, A or not) ends
at most at `yF` or falls, and its landing (the height's low four bits cleared) is at most at `yF`. So from the pairs no frame rises past the screen's top (where the
height's byte wraps above `yF`) -/
def floorOK (step : VS → Bool → VS) (yF : Nat) (q : VS × Ctr) : Bool :=
  decide (q.1.y.toNat ≤ yF) && [true, false].all fun a =>
    (decide ((step q.1 a).y.toNat ≤ yF) || Jump.falling (step q.1 a)) && decide (((step q.1 a).y &&& 0xF0).toNat ≤ yF)

/-- (round 46, page `1-1/c-7-8-13-FloorLand.md`) **The floor's height and the vertical page on a pair**: the state is at most at the height `yF`, and each next frame
(`step`, A or not) has the vertical page 1 after the movement routine (`pg`), ends at most at `yF` or falls to at most `yL` (into the floor's row, where the real frame
lands: `RoomJoin.RoomRun.InRoom.landW`), and its landing (the height's low four bits cleared) is at most at `yF`. In place of `floorOK` in the check: no frame from the
pairs rises past the screen's top, and none falls deeper than `yL`. And the landing is at `yC` or lower: a stand that a run of the check lands on is not on the
room's top row (`yC` = 16, one row) -/
def floorOKP (step : VS → Bool → VS) (pg : VS → Bool → Bool) (yF yL yC : Nat) (q : VS × Ctr) : Bool :=
  decide (q.1.y.toNat ≤ yF) && [true, false].all fun a =>
    pg q.1 a && (decide ((step q.1 a).y.toNat ≤ yF) || (Jump.falling (step q.1 a) && decide ((step q.1 a).y.toNat ≤ yL))) &&
      decide (((step q.1 a).y &&& 0xF0).toNat ≤ yF) && decide (yC ≤ ((step q.1 a).y &&& 0xF0).toNat)

/-- **The check on the ROM of the runs in the air**: the closure of the entries is found within `fuel` layers, and every pair of it has its counters within the
bounds and the floor's height (`floorOK`, since round 44; since round 46 `floorOKP`, with the vertical page `pg` and the landing window up to `yL`) -/
def airRunB (step : VS → Bool → VS) (pg : VS → Bool → Bool) (off : UInt8 → UInt8 → VS) (F : List UInt8) (L0 : List VS) (yT yF yL yC rmin : Nat)
    (PB goal : Int) (So : List Nat) (vS vF : Int) (fuel : Nat) : Bool :=
  let H0 := Std.HashSet.ofList (entries off F L0 yT yF rmin vF)
  let S := H0.toList
  match closeR (nextP step yT yF yL So vS vF) fuel H0 S S with
  | some L => L.all fun q => okC yT PB goal vF q && floorOKP step pg yF yL yC q
  | none => false

/-- (round 46) the rows of the stands of the check: from `rmin` on, at most at `yF` -/
def rowsOf (yF rmin : Nat) : List Nat := (List.range 16).filter fun r => decide (rmin ≤ r) && decide (16 * r ≤ yF)

/-- (round 46, page `1-1/c-7-8-13-FloorLand.md`) **The takeoffs from the rows keep the vertical page 1**: `pj y w` for every row of `rowsOf` and every stored speed `w` -/
def jumpPageOK (pj : UInt8 → UInt8 → Bool) (yF rmin : Nat) : Bool :=
  (rowsOf yF rmin).all fun r => (List.range 256).all fun w => pj (16 * r).toUInt8 w.toUInt8

theorem mem_hs_insert {H : Std.HashSet (VS × Ctr)} {t q : VS × Ctr} : q ∈ H.insert t ↔ q = t ∨ q ∈ H := by
  rw [Std.HashSet.mem_insert]
  constructor
  · rintro (h | h)
    · exact Or.inl (eq_of_beq h).symm
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (by rw [h]; exact beq_self_eq_true t)
    · exact Or.inr h

/-- what `addNew` does: `H` gets the pairs of the list, and `G` the pairs of the list not in `H` -/
theorem addNew_spec : ∀ (ts : List (VS × Ctr)) (H : Std.HashSet (VS × Ctr)) (G : List (VS × Ctr)),
    (∀ q, q ∈ (addNew H G ts).1 ↔ q ∈ H ∨ q ∈ ts) ∧ (∀ q, q ∈ (addNew H G ts).2 ↔ q ∈ G ∨ (q ∈ ts ∧ q ∉ H))
  | [], H, G => ⟨fun q => by simp [addNew], fun q => by simp [addNew]⟩
  | t :: ts, H, G => by
    unfold addNew
    by_cases hc : H.contains t = true
    · rw [if_pos hc]
      have ht : t ∈ H := Std.HashSet.mem_iff_contains.2 hc
      obtain ⟨i1, i2⟩ := addNew_spec ts H G
      refine ⟨fun q => ?_, fun q => ?_⟩
      · rw [i1 q, List.mem_cons]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl h
          · subst h
            exact Or.inl ht
          · exact Or.inr h
      · rw [i2 q, List.mem_cons]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, h2⟩
        · rintro (h | ⟨h1 | h1, h2⟩)
          · exact Or.inl h
          · subst h1
            exact absurd ht h2
          · exact Or.inr ⟨h1, h2⟩
    · rw [if_neg hc]
      have ht : t ∉ H := fun h => hc (Std.HashSet.mem_iff_contains.1 h)
      obtain ⟨i1, i2⟩ := addNew_spec ts (H.insert t) (t :: G)
      refine ⟨fun q => ?_, fun q => ?_⟩
      · rw [i1 q, mem_hs_insert, List.mem_cons]
        constructor
        · rintro ((h | h) | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
      · rw [i2 q, List.mem_cons, mem_hs_insert, List.mem_cons]
        constructor
        · rintro ((h | h) | ⟨h1, h2⟩)
          · subst h
            exact Or.inr ⟨Or.inl rfl, ht⟩
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr h1, fun h => h2 (Or.inr h)⟩
        · rintro (h | ⟨h1 | h1, h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl h1)
          · by_cases e : q = t
            · exact Or.inl (Or.inl e)
            · exact Or.inr ⟨h1, fun h => h.elim e h2⟩

/-- the invariant of `closeR`: `H` holds the pairs of `acc`, the last layer is in `acc`, and the next pairs of every other pair of `acc` are in `acc` -/
def CInv (nx : VS × Ctr → List (VS × Ctr)) (H : Std.HashSet (VS × Ctr)) (F acc : List (VS × Ctr)) : Prop :=
  (∀ q, q ∈ H ↔ q ∈ acc) ∧ (∀ q ∈ F, q ∈ acc) ∧ (∀ q ∈ acc, q ∈ F ∨ ∀ t ∈ nx q, t ∈ acc)

theorem cinv_step {nx : VS × Ctr → List (VS × Ctr)} {H : Std.HashSet (VS × Ctr)} {F acc : List (VS × Ctr)} (hI : CInv nx H F acc) :
    CInv nx (addNew H [] (F.flatMap nx)).1 (addNew H [] (F.flatMap nx)).2 ((addNew H [] (F.flatMap nx)).2 ++ acc) := by
  obtain ⟨i1, i2, i3⟩ := hI
  obtain ⟨a1, a2⟩ := addNew_spec (F.flatMap nx) H []
  refine ⟨fun q => ?_, fun q hq => List.mem_append_left _ hq, fun q hq => ?_⟩
  · rw [a1 q, List.mem_append, a2 q, i1 q]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · by_cases e : q ∈ acc
        · exact Or.inr e
        · exact Or.inl (Or.inr ⟨h, e⟩)
    · rintro ((h | ⟨h1, _⟩) | h)
      · simp at h
      · exact Or.inr h1
      · exact Or.inl h
  · rcases List.mem_append.1 hq with h | h
    · exact Or.inl h
    · right
      intro t ht
      rcases i3 q h with hF | hc
      · have hts : t ∈ F.flatMap nx := List.mem_flatMap.2 ⟨q, hF, ht⟩
        by_cases e : t ∈ H
        · exact List.mem_append_right _ ((i1 t).1 e)
        · exact List.mem_append_left _ ((a2 t).2 (Or.inr ⟨hts, e⟩))
      · exact List.mem_append_right _ (hc t ht)

theorem closeR_spec {nx : VS × Ctr → List (VS × Ctr)} : ∀ (fuel : Nat) (H : Std.HashSet (VS × Ctr)) (F acc L : List (VS × Ctr)),
    CInv nx H F acc → closeR nx fuel H F acc = some L → (∀ q ∈ acc, q ∈ L) ∧ (∀ q ∈ L, ∀ t ∈ nx q, t ∈ L) := by
  intro fuel
  induction fuel with
  | zero =>
    intro H F acc L hI h
    unfold closeR at h
    split at h
    · rename_i hF
      cases h
      have hF' : F = [] := List.isEmpty_iff.1 hF
      refine ⟨fun q hq => hq, fun q hq t ht => ?_⟩
      rcases hI.2.2 q hq with h | h
      · rw [hF'] at h
        cases h
      · exact h t ht
    · cases h
  | succ fuel ih =>
    intro H F acc L hI h
    unfold closeR at h
    split at h
    · rename_i hF
      cases h
      have hF' : F = [] := List.isEmpty_iff.1 hF
      refine ⟨fun q hq => hq, fun q hq t ht => ?_⟩
      rcases hI.2.2 q hq with h | h
      · rw [hF'] at h
        cases h
      · exact h t ht
    · have hI' := cinv_step hI
      revert h
      cases hA : addNew H [] (F.flatMap nx) with
      | mk H' G =>
        intro h
        rw [hA] at hI'
        obtain ⟨r1, r2⟩ := ih H' G (G ++ acc) L hI' h
        exact ⟨fun q hq => r1 q (List.mem_append_right _ hq), r2⟩

/-- what `airRunB` gives: a list with the entries, closed, and the counters within the bounds -/
theorem airRun_spec {step : VS → Bool → VS} {pg : VS → Bool → Bool} {off : UInt8 → UInt8 → VS} {F : List UInt8} {L0 : List VS} {yT yF yL yC rmin : Nat}
    {PB goal : Int} {So : List Nat} {vS vF : Int} {fuel : Nat}
    (h : airRunB step pg off F L0 yT yF yL yC rmin PB goal So vS vF fuel = true) : ∃ L : List (VS × Ctr),
    (∀ q ∈ entries off F L0 yT yF rmin vF, q ∈ L) ∧ (∀ q ∈ L, okC yT PB goal vF q = true ∧ floorOKP step pg yF yL yC q = true) ∧
      (∀ q ∈ L, ∀ t ∈ nextP step yT yF yL So vS vF q, t ∈ L) := by
  unfold airRunB at h
  simp only at h
  split at h
  · rename_i L hL
    have hI : CInv (nextP step yT yF yL So vS vF) (Std.HashSet.ofList (entries off F L0 yT yF rmin vF))
        (Std.HashSet.ofList (entries off F L0 yT yF rmin vF)).toList (Std.HashSet.ofList (entries off F L0 yT yF rmin vF)).toList :=
      ⟨fun q => Std.HashSet.mem_toList.symm, fun q hq => hq, fun q hq => Or.inl hq⟩
    obtain ⟨r1, r2⟩ := closeR_spec fuel _ _ _ L hI hL
    refine ⟨L, fun q hq => r1 q ?_, fun q hq => by simpa only [Bool.and_eq_true] using List.all_eq_true.1 h q hq, r2⟩
    rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]
    exact hq
  · cases h

/-! ## The real frames -/

/-- two vertical states that are the same but, standing or falling, the jump force and the jump's origin (the same as `RoomJoin.SimV`) -/
def SimF (a b : VS) : Prop :=
  a.y = b.y ∧ a.mf = b.mf ∧ a.vy = b.vy ∧ a.dummy = b.dummy ∧ a.vfd = b.vfd ∧ a.st = b.st ∧ a.prevA = b.prevA ∧
    (a.st ≠ 0 → a.st ≠ 2 → a.vf = b.vf ∧ a.origin = b.origin)

theorem SimF.refl (a : VS) : SimF a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

theorem aa_sim {yT : Nat} {a b : VS} (h : SimF a b) : aa yT a = aa yT b := by
  obtain ⟨e1, _, _, _, _, e6, _, _⟩ := h
  unfold aa
  rw [e1, e6]

/-- `inc` does not see the jump force nor, standing or falling, the origin -/
theorem inc_sim {yT yF : Nat} {So : List Nat} {vS vF : Int} {a b : VS} (h : SimF a b) : inc yT yF So vS vF a = inc yT yF So vS vF b := by
  obtain ⟨_, _, _, _, _, e6, _, e8⟩ := h
  unfold inc
  by_cases h1 : a.st = 1
  · have e := (e8 (by rw [h1]; decide) (by rw [h1]; decide)).2
    rw [e, ← e6]
  · have h1' : ¬b.st = 1 := by rw [← e6]; exact h1
    rw [if_neg (fun h => h1 h.1), if_neg (fun h => h1' h.1)]

theorem cnt_sim {yT yF : Nat} {So : List Nat} {vS vF : Int} {c : Ctr} {s s' a b : VS} (hs : SimF s s') (h : SimF a b) :
    cnt yT yF So vS vF c s a = cnt yT yF So vS vF c s' b := by
  unfold cnt
  rw [aa_sim h, h.2.2.2.2.2.1, inc_sim hs]

theorem c0y_sim {yT y : Nat} {vF : Int} {a b : VS} (h : SimF a b) : c0y yT y vF a = c0y yT y vF b := by
  unfold c0y
  rw [aa_sim h, h.2.2.2.2.2.1]

theorem aa_true {yT : Nat} {s : VS} (h : aa yT s = true) : s.st ≠ 0 ∧ s.y.toNat < yT := by
  unfold aa at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  exact h

theorem aa_false {yT : Nat} {s : VS} (h : aa yT s = false) : ¬(s.st ≠ 0 ∧ s.y.toNat < yT) := by
  intro ⟨h1, h2⟩
  unfold aa at h
  simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h
  rcases h with h | h
  · exact h1 h
  · exact h h2

theorem aa_of {yT : Nat} {s : VS} (h : s.st ≠ 0 ∧ s.y.toNat < yT) : aa yT s = true := by
  unfold aa
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
  exact h

/-- the counters of the real frames from first control `C`: at `C` `cstart`; after a stand from its height; in the air `cnt` -/
def cntAt (yT yF : Nat) (So : List Nat) (vS vF : Int) (vs : Nat → VS) (C : Nat) : Nat → Ctr
  | 0 => cstart
  | d + 1 => if (vs (C + d)).st = 0 then c0y yT (vs (C + d)).y.toNat vF (vs (C + d + 1))
    else cnt yT yF So vS vF (cntAt yT yF So vS vF vs C d) (vs (C + d)) (vs (C + d + 1))

/-- what the counters say of the frame `n`: a stand at `yT` and every frame after it above (`f`); a frame `T` before, left of `PB`, with `n` at most `D` right of
it (`b`) -/
def Sem (yT : Nat) (vs : Nat → VS) (P : Nat → Int) (C : Nat) (PB : Int) (n : Nat) (c : Ctr) : Prop :=
  (c.f = true → ∃ T, C ≤ T ∧ T ≤ n ∧ (vs T).st = 0 ∧ (vs T).y.toNat = yT ∧ ∀ j, T < j → j ≤ n → (vs j).st ≠ 0 ∧ (vs j).y.toNat < yT) ∧
  (∀ D, c.b = some D → ∃ T, C ≤ T ∧ T ≤ n ∧ P T < PB ∧ P n ≤ P T + D)

theorem sem_zero {yT : Nat} {vs : Nat → VS} {P : Nat → Int} {C : Nat} {PB : Int} {n : Nat} : Sem yT vs P C PB n Ctr.zero :=
  ⟨fun h => by simp [Ctr.zero] at h, fun _ h => by simp [Ctr.zero] at h⟩

/-- **What the counters of the real frames say**, from the bound of the low frames (`hlow`), of the first frame (`hP1`), and of each frame's move: at most `vS`
in a jump from a height other than `yF` and `yT` (`hslow`), at most `vF` else (`hmove`) -/
theorem sem_run {yT yF : Nat} {So : List Nat} {vS vF : Int} {vs : Nat → VS} {P : Nat → Int} {C t0 : Nat} {PB P1 : Int}
    (hlow : ∀ n, C ≤ n → n < t0 → Low yT (vs n) → P n < PB) (hP1 : P C ≤ P1) (h1 : P1 < PB)
    (hmove : ∀ n, C ≤ n → n < t0 → P (n + 1) ≤ P n + vF)
    (hslow : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 1 → (vs n).origin.toNat ≠ yF → (vs n).origin.toNat ≠ yT →
      (vs n).origin.toNat ∈ So → P (n + 1) ≤ P n + vS) :
    ∀ d, C + d < t0 → Sem yT vs P C PB (C + d) (cntAt yT yF So vS vF vs C d)
  | 0, _ => by
    refine ⟨fun h => by simp [cntAt, cstart] at h, fun D h => ?_⟩
    simp only [cntAt, cstart, Option.some.injEq] at h
    subst h
    refine ⟨C, Nat.le_refl _, by omega, by omega, ?_⟩
    simp
  | d + 1, hd => by
    have ih := sem_run hlow hP1 h1 hmove hslow d (by omega)
    have e : C + (d + 1) = C + d + 1 := by omega
    rw [e] at hd ⊢
    show Sem yT vs P C PB (C + d + 1)
      (if (vs (C + d)).st = 0 then c0y yT (vs (C + d)).y.toNat vF (vs (C + d + 1))
        else cnt yT yF So vS vF (cntAt yT yF So vS vF vs C d) (vs (C + d)) (vs (C + d + 1)))
    -- a frame in the air that is not above is low, left of `PB`
    have lowAir : (vs (C + d + 1)).st ≠ 0 → aa yT (vs (C + d + 1)) = false → P (C + d + 1) < PB := fun h0 ha =>
      hlow (C + d + 1) (by omega) hd ⟨aa_false ha, fun h => h0 h.1⟩
    by_cases hs : (vs (C + d)).st = 0
    · rw [if_pos hs]
      unfold c0y
      by_cases h0 : (vs (C + d + 1)).st = 0
      · rw [if_pos h0]
        exact sem_zero
      · rw [if_neg h0]
        by_cases ha : aa yT (vs (C + d + 1)) = true
        · rw [if_pos ha]
          have hA := aa_true ha
          by_cases hy : (vs (C + d)).y.toNat = yT
          · rw [if_pos hy]
            refine ⟨fun _ => ⟨C + d, by omega, by omega, hs, hy, fun j hj1 hj2 => (by rw [show j = C + d + 1 by omega]; exact hA)⟩, fun D h => (by cases h)⟩
          · rw [if_neg hy]
            refine ⟨fun h => (by cases h), fun D h => ?_⟩
            simp only [Option.some.injEq] at h
            subst h
            have hL : Low yT (vs (C + d)) := ⟨fun h => h.1 hs, fun h => hy h.2⟩
            exact ⟨C + d, by omega, by omega, hlow (C + d) (by omega) (by omega) hL, hmove (C + d) (by omega) (by omega)⟩
        · rw [if_neg ha]
          refine ⟨fun h => (by cases h), fun D h => ?_⟩
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨C + d + 1, by omega, by omega, lowAir h0 (by simpa using ha), by omega⟩
    · rw [if_neg hs]
      unfold cnt
      obtain ⟨ihf, ihb⟩ := ih
      by_cases h0 : (vs (C + d + 1)).st = 0
      · rw [if_pos h0]
        exact sem_zero
      · rw [if_neg h0]
        by_cases ha : aa yT (vs (C + d + 1)) = true
        · rw [if_pos ha]
          have hA := aa_true ha
          -- this frame's move
          have hinc : P (C + d + 1) ≤ P (C + d) + inc yT yF So vS vF (vs (C + d)) := by
            unfold inc
            split
            · rename_i hc
              exact hslow (C + d) (by omega) hd hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
            · exact hmove (C + d) (by omega) (by omega)
          refine ⟨fun hf => ?_, fun D hD => ?_⟩
          · obtain ⟨T, t1, t2, t3, t4, t5⟩ := ihf hf
            refine ⟨T, t1, by omega, t3, t4, fun j hj1 hj2 => ?_⟩
            rcases Nat.lt_or_ge j (C + d + 1) with h | h
            · exact t5 j hj1 (by omega)
            · rw [show j = C + d + 1 by omega]
              exact hA
          · simp only at hD
            cases hb' : (cntAt yT yF So vS vF vs C d).b with
            | none =>
              rw [hb'] at hD
              cases hD
            | some D' =>
              rw [hb'] at hD
              simp only [Option.map_some, Option.some.injEq] at hD
              obtain ⟨T, t1, t2, t3, t4⟩ := ihb D' hb'
              exact ⟨T, t1, by omega, t3, by omega⟩
        · rw [if_neg ha]
          refine ⟨fun hf => (by simp at hf), fun D hD => ?_⟩
          simp only [Option.some.injEq] at hD
          subst hD
          exact ⟨C + d + 1, by omega, by omega, lowAir h0 (by simpa using ha), by omega⟩

/-- a stand on a whole row: its height is `16 r` for its row `r < 16` -/
theorem row_of {y : UInt8} (h : y &&& 0x0F = 0) : 16 * (y.toNat / 16) = y.toNat ∧ y.toNat / 16 < 16 ∧ (16 * (y.toNat / 16)).toUInt8 = y := by
  have key : ∀ n : Fin 256, (UInt8.ofNat n.val &&& 0x0F = 0) → (UInt8.ofNat n.val).toNat % 16 = 0 := by decide +kernel
  have h2 := key ⟨y.toNat, y.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at h2
  have h3 := h2 h
  have h4 := y.toNat_lt
  have e : 16 * (y.toNat / 16) = y.toNat := by omega
  refine ⟨e, by omega, ?_⟩
  rw [e]
  exact UInt8.ofNat_toNat

/-- **The condition of the old field `offTop` from the facts of single frames and the check**: a stand at `yT` before `t0`, and every frame after it before `t0`
in the air above `yT`. `hlow` is what the fields (b) and (c) give (`low_of_steps`), `hfl` the field (d), `hslow` the field (f) -/
theorem offTop_of_runs {step : VS → Bool → VS} {pg : VS → Bool → Bool} {off : UInt8 → UInt8 → VS} {F : List UInt8} {L0 : List VS} {yT yF yL yC rmin : Nat}
    {PB goal : Int} {So : List Nat} {vS vF : Int} {fuel : Nat}
    (hck : airRunB step pg off F L0 yT yF yL yC rmin PB goal So vS vF fuel = true)
    (hsim : ∀ a b p, SimF a b → a.st ≠ 0 → SimF (step a p) (step b p))
    {vs : Nat → VS} {P : Nat → Int} {C t0 : Nat} {P1 : Int}
    (hCt : C < t0) (hC0 : vs C ∈ L0)
    (hair : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st ≠ 0 → (vs (n + 1)).st ≠ 0 → ∃ a, vs (n + 1) = step (vs n) a ∧ inWin yF yL (step (vs n) a) = false)
    (hjump : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 0 → (vs (n + 1)).st ≠ 0 →
      (∃ w, vs (n + 1) = off (vs n).y w) ∨ (∃ p, vs (n + 1) = { vs n with st := 2, prevA := p }))
    (hok : ∀ n, C ≤ n → n < t0 → (vs n).st = 0 → (vs n).vy = 0 ∧ (vs n).mf = 0 ∧ (vs n).y &&& 0x0F = 0 ∧ (vs n).vfd ∈ F)
    (hrow : ∀ n, C ≤ n → n < t0 → (vs n).st = 0 → 16 * rmin ≤ (vs n).y.toNat)
    (hfl : ∀ n, C ≤ n → n < t0 → (vs n).y.toNat ≤ yF)
    (hlow : ∀ n, C ≤ n → n < t0 → Low yT (vs n) → P n < PB)
    (hmove : ∀ n, C ≤ n → n < t0 → P (n + 1) ≤ P n + vF)
    (hslow : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 1 → (vs n).origin.toNat ≠ yF → (vs n).origin.toNat ≠ yT →
      (vs n).origin.toNat ∈ So → P (n + 1) ≤ P n + vS)
    (hpast : goal ≤ P t0) (hP1 : P C ≤ P1) (h1 : P1 < PB) (hPB : PB + vF ≤ goal) :
    ∃ T, C ≤ T ∧ T < t0 ∧ (vs T).st = 0 ∧ (vs T).y.toNat = yT ∧ ∀ j, T < j → j < t0 → (vs j).st ≠ 0 ∧ (vs j).y.toNat < yT := by
  obtain ⟨L, hE, hO, hN⟩ := airRun_spec hck
  -- every frame in the air is a pair of `L` up to `SimF`, with its counters
  have inv : ∀ d, C + d < t0 → (vs (C + d)).st ≠ 0 → ∃ q ∈ L, SimF (vs (C + d)) q.1 ∧ q.2 = cntAt yT yF So vS vF vs C d := by
    intro d
    induction d with
    | zero =>
      intro _ _
      refine ⟨(vs C, cstart), hE _ ?_, SimF.refl _, rfl⟩
      unfold entries
      exact List.mem_append_left _ (List.mem_map.2 ⟨_, hC0, rfl⟩)
    | succ d ih =>
      intro hd hst
      have e : C + (d + 1) = C + d + 1 := by omega
      rw [e] at hst ⊢
      show ∃ q ∈ L, SimF (vs (C + d + 1)) q.1 ∧ q.2 =
        (if (vs (C + d)).st = 0 then c0y yT (vs (C + d)).y.toNat vF (vs (C + d + 1))
          else cnt yT yF So vS vF (cntAt yT yF So vS vF vs C d) (vs (C + d)) (vs (C + d + 1)))
      by_cases hs : (vs (C + d)).st = 0
      · rw [if_pos hs]
        obtain ⟨k1, k2, k3, k4⟩ := hok (C + d) (by omega) (by omega) hs
        obtain ⟨ey, hr, er⟩ := row_of k3
        have hfl' := hfl (C + d) (by omega) (by omega)
        have hrm := hrow (C + d) (by omega) (by omega) hs
        have hrr : (vs (C + d)).y.toNat / 16 ∈ (List.range 16).filter fun r => decide (rmin ≤ r) && decide (16 * r ≤ yF) :=
          List.mem_filter.2 ⟨List.mem_range.2 hr, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
        have hmemE : ∀ t, (t, c0y yT (16 * ((vs (C + d)).y.toNat / 16)) vF t) ∈ entries off F L0 yT yF rmin vF → SimF (vs (C + d + 1)) t →
            ∃ q ∈ L, SimF (vs (C + d + 1)) q.1 ∧ q.2 = c0y yT (vs (C + d)).y.toNat vF (vs (C + d + 1)) := by
          intro t ht hsm
          refine ⟨_, hE _ ht, hsm, ?_⟩
          show c0y yT (16 * ((vs (C + d)).y.toNat / 16)) vF t = c0y yT (vs (C + d)).y.toNat vF (vs (C + d + 1))
          rw [ey]
          exact (c0y_sim hsm).symm
        rcases hjump (C + d) (by omega) (by omega) hs hst with ⟨w, hw⟩ | ⟨p, hp⟩
        · apply hmemE (off (vs (C + d)).y w) _ (by rw [hw]; exact SimF.refl _)
          unfold entries
          apply List.mem_append_right
          refine List.mem_flatMap.2 ⟨(vs (C + d)).y.toNat / 16, hrr, ?_⟩
          apply List.mem_append_left
          refine List.mem_map.2 ⟨w.toNat, List.mem_range.2 w.toNat_lt, ?_⟩
          have ew : w.toNat.toUInt8 = w := UInt8.ofNat_toNat
          rw [er, ew]
        · let t := walk ((vs (C + d)).y.toNat / 16) (vs (C + d)).vfd (vs (C + d)).dummy p
          apply hmemE t
          · unfold entries
            apply List.mem_append_right
            refine List.mem_flatMap.2 ⟨(vs (C + d)).y.toNat / 16, hrr, ?_⟩
            apply List.mem_append_right
            refine List.mem_flatMap.2 ⟨(vs (C + d)).vfd, k4, ?_⟩
            refine List.mem_flatMap.2 ⟨(vs (C + d)).dummy.toNat, List.mem_range.2 (vs (C + d)).dummy.toNat_lt, ?_⟩
            have ed : (vs (C + d)).dummy.toNat.toUInt8 = (vs (C + d)).dummy := UInt8.ofNat_toNat
            rw [ed]
            cases p <;> simp [t]
          · rw [hp]
            refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, fun _ h2 => absurd rfl h2⟩
            · show (vs (C + d)).y = (16 * ((vs (C + d)).y.toNat / 16)).toUInt8
              exact er.symm
            · show (vs (C + d)).mf = 0
              exact k2
            · show (vs (C + d)).vy = 0
              exact k1
      · rw [if_neg hs]
        obtain ⟨q, hq, hsq, hcq⟩ := ih (by omega) hs
        obtain ⟨a, ha, hwin⟩ := hair (C + d) (by omega) (by omega) hs hst
        have hs' := hsim _ _ a hsq hs
        have hwin' : inWin yF yL (step q.1 a) = false := by
          rw [← hwin]
          unfold inWin Jump.falling
          rw [hs'.1, hs'.2.2.1]
        rw [← ha] at hs'
        have hy : (step q.1 a).y.toNat ≤ yF := by
          rw [← hs'.1]
          exact hfl (C + d + 1) (by omega) (by omega)
        have hmem : (step q.1 a, cnt yT yF So vS vF q.2 q.1 (step q.1 a)) ∈ nextP step yT yF yL So vS vF q := by
          unfold nextP
          refine List.mem_map.2 ⟨a, ?_, rfl⟩
          rw [List.mem_filter]
          refine ⟨by cases a <;> simp, by simp [hwin', hy]⟩
        refine ⟨_, hN q hq _ hmem, hs', ?_⟩
        show cnt yT yF So vS vF q.2 q.1 (step q.1 a) = cnt yT yF So vS vF (cntAt yT yF So vS vF vs C d) (vs (C + d)) (vs (C + d + 1))
        rw [hcq]
        exact (cnt_sim hsq hs').symm
  have hsem := sem_run hlow hP1 h1 hmove hslow
  have hn1 : C + (t0 - 1 - C) = t0 - 1 := by omega
  have hlast := hmove (t0 - 1) (by omega) (by omega)
  rw [show t0 - 1 + 1 = t0 by omega] at hlast
  by_cases hST : (vs (t0 - 1)).st = 0 ∧ (vs (t0 - 1)).y.toNat = yT
  · exact ⟨t0 - 1, by omega, by omega, hST.1, hST.2, fun j h1 h2 => absurd h2 (by omega)⟩
  by_cases hAA : (vs (t0 - 1)).st ≠ 0 ∧ (vs (t0 - 1)).y.toNat < yT
  · obtain ⟨q, hq, hsq, hcq⟩ := inv (t0 - 1 - C) (by omega) (by rw [hn1]; exact hAA.1)
    have hok' := (hO q hq).1
    have hS := hsem (t0 - 1 - C) (by omega)
    rw [hn1] at hS
    have haq : aa yT q.1 = true := by
      have := aa_sim (yT := yT) hsq
      rw [← this, hn1]
      exact aa_of hAA
    unfold okC at hok'
    rw [haq, hcq] at hok'
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at hok'
    obtain ⟨Sf, Sb⟩ := hS
    rcases hok' with hf | hb
    · obtain ⟨T, t1, t2, t3, t4, t5⟩ := Sf hf
      exact ⟨T, t1, by omega, t3, t4, fun j hj1 hj2 => t5 j hj1 (by omega)⟩
    · exfalso
      revert hb Sb
      cases (cntAt yT yF So vS vF vs C (t0 - 1 - C)).b with
      | none => intro _ hb; simp at hb
      | some D =>
        intro Sb hb
        have hD : PB + D + vF ≤ goal := by simpa using hb
        obtain ⟨T, t1, t2, t3, t4⟩ := Sb D rfl
        omega
  · exfalso
    have hb := hlow (t0 - 1) (by omega) (by omega) ⟨hAA, hST⟩
    omega

/-- (round 44, page `1-1/c-7-8-12-HighStand.md`; since round 46 page `1-1/c-7-8-13-FloorLand.md`) **Every frame before `t0` ends at most at the floor's height, and
starts with the vertical page 1**, from the check (`floorOKP` on every pair, `jumpPageOK` on the takeoffs) and facts of single frames, with no field. `hi n` is the
vertical page 1 at the start of frame `n + 1`. By induction from first control, as in `offTop_of_runs`: every frame in the air is a pair of the check up to `SimF`, and the
pairs are at most at `yF`. A frame in the air (`hair`) is the check's step, or its landing; with the vertical page 1 at its start it ends with the page of the step's
machine (`pg`, 1 on the pairs; the same on `SimF` states, `hpsim`), and a fall from the page 1 into the floor's row (deeper than `yF`, at most `yL`) lands. So a frame
that stays in the air ends at most at `yF` (`floorOKP`: the step ends at most at `yF` or falls to at most `yL`, and that lands), and a landing ends at the landing's
height of the step. A stand stays or lands lower and keeps the page (`hstand`); a frame from a stand is an entry (a takeoff, with the page of `pj`, or a fall off it,
keeping the page). Until round 45 the step past `yF` that stays in the air was the field `floorLand` (`hfloor`) -/
theorem floor_of_runs {step : VS → Bool → VS} {pg : VS → Bool → Bool} {off : UInt8 → UInt8 → VS} {F : List UInt8} {L0 : List VS} {yT yF yL yC rmin : Nat}
    {PB goal : Int} {So : List Nat} {vS vF : Int} {fuel : Nat}
    (hck : airRunB step pg off F L0 yT yF yL yC rmin PB goal So vS vF fuel = true)
    (hsim : ∀ a b p, SimF a b → a.st ≠ 0 → SimF (step a p) (step b p))
    (hpsim : ∀ a b p, SimF a b → a.st ≠ 0 → pg a p = pg b p)
    {pj : UInt8 → UInt8 → Bool} (hpj : jumpPageOK pj yF rmin = true)
    {vs : Nat → VS} {hi : Nat → Prop} {C t0 : Nat}
    (hC0 : vs C ∈ L0) (hiC : hi C) (hCs : (vs C).st ≠ 0)
    (hair : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st ≠ 0 → hi n → ∃ a,
      (((step (vs n) a).st ≠ 0 ∧ vs (n + 1) = step (vs n) a) ∨ ((vs (n + 1)).st = 0 ∧ (vs (n + 1)).y = (step (vs n) a).y &&& 0xF0)) ∧
      (pg (vs n) a = true → hi (n + 1)) ∧
      (pg (vs n) a = true → inWin yF yL (step (vs n) a) = true → (vs (n + 1)).st = 0))
    (hstand : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 0 → (vs (n + 1)).st = 0 → (vs (n + 1)).y = (vs n).y ∧ (hi n → hi (n + 1)))
    (hjump : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 0 → (vs (n + 1)).st ≠ 0 →
      (∃ w, vs (n + 1) = off (vs n).y w ∧ (hi n → pj (vs n).y w = true → hi (n + 1))) ∨
        (∃ p, vs (n + 1) = { vs n with st := 2, prevA := p } ∧ (hi n → hi (n + 1))))
    (hok : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 0 → (vs n).vy = 0 ∧ (vs n).mf = 0 ∧ (vs n).y &&& 0x0F = 0 ∧ (vs n).vfd ∈ F)
    (hrow : ∀ n, C ≤ n → n + 1 < t0 → (vs n).st = 0 → 16 * rmin ≤ (vs n).y.toNat) :
    ∀ n, C ≤ n → n < t0 → (vs n).y.toNat ≤ yF ∧ hi n ∧ ((vs n).st = 0 → yC ≤ (vs n).y.toNat) := by
  obtain ⟨L, hE, hO, hN⟩ := airRun_spec hck
  -- what `floorOKP` says of a pair of the check and its next frames
  have hfo : ∀ q ∈ L, q.1.y.toNat ≤ yF ∧ ∀ a, pg q.1 a = true ∧ ((step q.1 a).y.toNat ≤ yF ∨ (Jump.falling (step q.1 a) = true ∧ (step q.1 a).y.toNat ≤ yL)) ∧
      ((step q.1 a).y &&& 0xF0).toNat ≤ yF ∧ yC ≤ ((step q.1 a).y &&& 0xF0).toNat := by
    intro q hq
    have h := (hO q hq).2
    unfold floorOKP at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true] at h
    obtain ⟨h1, ⟨⟨⟨h2, h3⟩, h4⟩, h4'⟩, ⟨⟨⟨h5, h6⟩, h7⟩, h7'⟩⟩ := h
    refine ⟨h1, fun a => ?_⟩
    cases a
    · exact ⟨h5, h6, h7, h7'⟩
    · exact ⟨h2, h3, h4, h4'⟩
  have inv : ∀ d, C + d < t0 → (vs (C + d)).y.toNat ≤ yF ∧ hi (C + d) ∧ ((vs (C + d)).st ≠ 0 → ∃ q ∈ L, SimF (vs (C + d)) q.1) ∧
      ((vs (C + d)).st = 0 → yC ≤ (vs (C + d)).y.toNat) := by
    intro d
    induction d with
    | zero =>
      intro _
      have hm : (vs C, cstart) ∈ L := hE _ (by unfold entries; exact List.mem_append_left _ (List.mem_map.2 ⟨_, hC0, rfl⟩))
      exact ⟨(hfo _ hm).1, hiC, fun _ => ⟨_, hm, SimF.refl _⟩, fun h => absurd h hCs⟩
    | succ d ih =>
      intro hd
      have e : C + (d + 1) = C + d + 1 := by omega
      rw [e]
      obtain ⟨ih1, ihh, ih2, ihc⟩ := ih (by omega)
      by_cases hs : (vs (C + d)).st = 0
      · by_cases hs' : (vs (C + d + 1)).st = 0
        · obtain ⟨k1, k2⟩ := hstand (C + d) (by omega) (by omega) hs hs'
          exact ⟨by rw [k1]; exact ih1, k2 ihh, fun h => absurd hs' h, fun _ => by rw [k1]; exact ihc hs⟩
        · -- a takeoff or a fall off the stand: an entry of the check
          obtain ⟨k1, k2, k3, k4⟩ := hok (C + d) (by omega) (by omega) hs
          obtain ⟨_, hr, er⟩ := row_of k3
          have hrm := hrow (C + d) (by omega) (by omega) hs
          have hrr : (vs (C + d)).y.toNat / 16 ∈ rowsOf yF rmin :=
            List.mem_filter.2 ⟨List.mem_range.2 hr, by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩
          have hmemE : ∀ t, (t, c0y yT (16 * ((vs (C + d)).y.toNat / 16)) vF t) ∈ entries off F L0 yT yF rmin vF → SimF (vs (C + d + 1)) t →
              (vs (C + d + 1)).y.toNat ≤ yF ∧ ((vs (C + d + 1)).st ≠ 0 → ∃ q ∈ L, SimF (vs (C + d + 1)) q.1) := by
            intro t ht hsm
            have hm := hE _ ht
            refine ⟨?_, fun _ => ⟨_, hm, hsm⟩⟩
            rw [hsm.1]
            exact (hfo _ hm).1
          rcases hjump (C + d) (by omega) (by omega) hs hs' with ⟨w, hw, hwp⟩ | ⟨p, hp, hpp⟩
          · have hpw : pj (vs (C + d)).y w = true := by
              have h := List.all_eq_true.1 (List.all_eq_true.1 hpj _ hrr) w.toNat (List.mem_range.2 w.toNat_lt)
              have ew : w.toNat.toUInt8 = w := UInt8.ofNat_toNat
              rw [ew, er] at h
              exact h
            obtain ⟨m1, m2⟩ := hmemE (off (vs (C + d)).y w) (by
              unfold entries
              apply List.mem_append_right
              refine List.mem_flatMap.2 ⟨(vs (C + d)).y.toNat / 16, hrr, ?_⟩
              apply List.mem_append_left
              refine List.mem_map.2 ⟨w.toNat, List.mem_range.2 w.toNat_lt, ?_⟩
              have ew : w.toNat.toUInt8 = w := UInt8.ofNat_toNat
              rw [er, ew]) (by rw [hw]; exact SimF.refl _)
            exact ⟨m1, hwp ihh hpw, m2, fun h => absurd h hs'⟩
          · let t := walk ((vs (C + d)).y.toNat / 16) (vs (C + d)).vfd (vs (C + d)).dummy p
            obtain ⟨m1, m2⟩ := hmemE t (by
                unfold entries
                apply List.mem_append_right
                refine List.mem_flatMap.2 ⟨(vs (C + d)).y.toNat / 16, hrr, ?_⟩
                apply List.mem_append_right
                refine List.mem_flatMap.2 ⟨(vs (C + d)).vfd, k4, ?_⟩
                refine List.mem_flatMap.2 ⟨(vs (C + d)).dummy.toNat, List.mem_range.2 (vs (C + d)).dummy.toNat_lt, ?_⟩
                have ed : (vs (C + d)).dummy.toNat.toUInt8 = (vs (C + d)).dummy := UInt8.ofNat_toNat
                rw [ed]
                cases p <;> simp [t]) (by
                rw [hp]
                refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl, fun _ h2 => absurd rfl h2⟩
                · show (vs (C + d)).y = (16 * ((vs (C + d)).y.toNat / 16)).toUInt8
                  exact er.symm
                · show (vs (C + d)).mf = 0
                  exact k2
                · show (vs (C + d)).vy = 0
                  exact k1)
            exact ⟨m1, hpp ihh, m2, fun h => absurd h hs'⟩
      · obtain ⟨q, hq, hsq⟩ := ih2 hs
        have hfa := (hfo q hq).2
        obtain ⟨a, hcase, hpage, hlandF⟩ := hair (C + d) (by omega) (by omega) hs ihh
        have hs2 := hsim _ _ a hsq hs
        have hpgv : pg (vs (C + d)) a = true := by rw [hpsim _ _ a hsq hs]; exact (hfa a).1
        have hi1 := hpage hpgv
        rcases hcase with ⟨hst1, ha⟩ | ⟨hst0, hy0⟩
        · -- in the air: the step, not into the landing window (it would land)
          have hwq : inWin yF yL (step q.1 a) = false := by
            cases hw : inWin yF yL (step q.1 a) with
            | false => rfl
            | true =>
              exfalso
              have hw' : inWin yF yL (step (vs (C + d)) a) = true := by
                rw [← hw]
                unfold inWin Jump.falling
                rw [hs2.1, hs2.2.2.1]
              have h0 := hlandF hpgv hw'
              rw [ha] at h0
              exact hst1 h0
          have hy : (step q.1 a).y.toNat ≤ yF := by
            rcases (hfa a).2.1 with h | ⟨hf, hyl⟩
            · exact h
            · by_cases hgt : yF < (step q.1 a).y.toNat
              · exfalso
                have : inWin yF yL (step q.1 a) = true := by
                  unfold inWin
                  simp only [hf, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
                  exact ⟨by omega, hyl⟩
                rw [hwq] at this
                exact absurd this (by decide)
              · omega
          rw [← ha] at hs2
          have hmem : (step q.1 a, cnt yT yF So vS vF q.2 q.1 (step q.1 a)) ∈ nextP step yT yF yL So vS vF q := by
            unfold nextP
            refine List.mem_map.2 ⟨a, ?_, rfl⟩
            rw [List.mem_filter]
            refine ⟨by cases a <;> simp, by simp [hwq, hy]⟩
          refine ⟨?_, hi1, fun _ => ⟨_, hN q hq _ hmem, hs2⟩, fun h => by rw [ha] at h; exact absurd h hst1⟩
          rw [hs2.1]
          exact hy
        · -- a landing: at the landing's height of the step, at `yC` or lower
          refine ⟨?_, hi1, fun h => absurd hst0 h, fun _ => ?_⟩
          · rw [hy0, hs2.1]
            exact (hfa a).2.2.1
          · rw [hy0, hs2.1]
            exact (hfa a).2.2.2
  intro n hn1 hn2
  have h := inv (n - C) (by omega)
  rw [show C + (n - C) = n by omega] at h
  exact ⟨h.1, h.2.1, h.2.2.2⟩

/-- **Every low frame before `t0` is left of `PB`**, by induction from the fields (b) (`hside`: from a low frame left of `PB`) and (c) (`htop`: from a frame above
or standing at `yT`), and the first frame (`hP1`) -/
theorem low_of_steps {yT : Nat} {vs : Nat → VS} {P : Nat → Int} {C t0 : Nat} {PB P1 : Int}
    (hside : ∀ n, C ≤ n → n + 1 < t0 → Low yT (vs n) → P n < PB → Low yT (vs (n + 1)) → P (n + 1) < PB)
    (htop : ∀ n, C ≤ n → n + 1 < t0 → ¬Low yT (vs n) → Low yT (vs (n + 1)) → P (n + 1) < PB)
    (hP1 : P C ≤ P1) (h1 : P1 < PB) :
    ∀ n, C ≤ n → n < t0 → Low yT (vs n) → P n < PB := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = C + d := ⟨n - C, by omega⟩
  induction d with
  | zero =>
    intro _ _
    simp only [Nat.add_zero]
    omega
  | succ d ih =>
    intro hd hL
    rw [show C + (d + 1) = C + d + 1 by omega] at hd hL ⊢
    by_cases hp : Low yT (vs (C + d))
    · exact hside (C + d) (by omega) hd hp (ih (by omega) (by omega) hp) hL
    · exact htop (C + d) (by omega) hd hp hL

end Smbrta.TopBand
