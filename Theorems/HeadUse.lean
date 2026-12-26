import Theorems.ReadTiles
import Theorems.SideFrame

/-!
# The read for the head in the room: when the code uses the byte (round 49)

Round 48 found the field `roomRead` (`ReadTiles.HeadFree`) and `SiteOK`'s head clause (`ReadTiles.ReadH`) false on a real run of a small player: he falls along
the left side of the room's block of bricks, the foot check pushes him into the block, and on two frames the block buffer routine's read for the head gives the
block's top-left brick. The code does not use that byte. After the read for the head the collision routine goes on to the foot check when the byte is the
empty tile; it takes a coin; and for any other byte it goes on to the foot check when the vertical speed is not negative, or when the height's low four bits
are below the bound of its test (`lowOf`). Only otherwise does it come to its test of the solid tiles (`solidAt`), and from there to the bump on a solid block
(`SideFrame.bumpAt`) or to the head's collision routine (`PipeWrites.headAt`), which bumps or breaks a brick.

This file states the clause that the measured runs of a small player meet:

* `HeadUse`, at the read for the head: the byte read is the empty tile or a coin, or the vertical speed is not negative, or the height's low four bits are below
  the bound. It is weaker than `ReadH` (`of_readH`) and than what `roomRead` gives with the walks' facts (`of_free`).
* `SolidNo`, at one instruction: the instruction is not the head check's test of the solid tiles. On the real machine the two say the same thing, by the code
  above (measured, not proved here).

`HeadUse` is true on the movie's room frames, on the round-48 run of a small player (where `roomRead` is false), and on own runs of a small player; it is false
on the round-48 run with a power-up, where a big player breaks a brick of the block from inside (`buffer-ctl-check … headuse`).

The first walks with the clause. `walkC`, `ScreenPage.walkS` with the paths ended at listed instructions, covers a frame none of whose instructions is listed
(`frame_of_walkC`); `walkTC` does the same to part c's `RoomMap.walkT` (`frame_of_walkTC`). With the places `noHeads (placesR …)` (no head clause: every tile
of the list at a read for the head) and the cut at `solidAt`:

* the room's walk of `ScreenPage.roomCheck` is `roomCheckC`, and `room_runC` gives the room's frames in the room's condition from `SiteOK` with no head clause
  and `SolidNo` (as `ScreenPage.room_run` does from `SiteOK`);
* the walk of the room's map of `RoomMap.mapCheck` is `mapCheckC`, and `rows_C` gives what `RoomMap.cond_of_rows`, `clean_of_rows`, `head_of_rows` and
  `bump_of_rows` give from `SiteOK`.

The two checks are proved in the private file `Proof/HeadUse.lean`.

What is not done: every other walk of the room's frames still asks `SiteOK` with the head clause (`ScreenPage.tilesFor`), and `Run.roomSites` gives it from
`roomRead`. So the route still asks `roomRead`. There is no game data in this file. Page: `1-1/d-2-4-2-19-HeadUse.md`.
-/

namespace Smbrta.HeadUse

open ScreenPage (Places readVal)
open ReadTiles (ReadH HeadFree ZeroIn ReadIn headSub readH_of_free)
open RoomMap (TilesIn)

/-! ## The places, from the symbols and the ROM -/

/-- the target of a relative branch at `a` -/
def relTarget (m : Machine) (a : UInt16) : UInt16 :=
  let o := romByte m (a + 1)
  if o < 0x80 then a + 2 + o.toUInt16 else a + 2 + o.toUInt16 - 0x100

/-- the place after the `(k + 1)`-th `BCC t` from `a` on, within `n` bytes (0 if there is none) -/
def findBcc (m : Machine) (a t : UInt16) (k : Nat) : Nat → UInt16
  | 0 => 0
  | n + 1 =>
    if romByte m a == 0x90 && relTarget m a == t then
      match k with
      | 0 => a + 2
      | k + 1 => findBcc m (a + 1) t k n
    else findBcc m (a + 1) t k n

/-- **The head check's test of the solid tiles**: the instruction after the collision routine's second `BCC` to the foot check. The first is the test of the
height against the upper extent; the second is the test of the height's low four bits, which comes only after a read for the head that gives a byte other
than the empty tile or a coin, with the vertical speed negative -/
def solidAt (sy : Syms) (m0 : Machine) : UInt16 := findBcc m0 sy.PlayerBGCollision sy.DoFootCheck 1 200

/-- the bound of the test of the height's low four bits: the operand of the compare before that `BCC` -/
def lowOf (sy : Syms) (m0 : Machine) : UInt8 := romByte m0 (solidAt sy m0 - 3)

/-- the RAM index of the player's vertical speed -/
def vyI (sy : Syms) : Nat := (sy.Player_Y_Speed &&& 0x7FF).toNat

/-- the RAM index of the player's height -/
def yI (sy : Syms) : Nat := (sy.Player_Y_Position &&& 0x7FF).toNat

/-! ## The clause -/

/-- **The clause at the read for the head** (round 49): at the block buffer routine's read with a head's offset, the byte read is the empty tile or a coin
(`P.headTiles`), or the vertical speed (at `vI`) is not negative, or the height's (at `hI`) low four bits are below `lo` -/
def HeadUse (P : Places) (vI hI : Nat) (lo : UInt8) (m : Machine) : Prop :=
  m.pc = P.read → m.ram.get! P.saveI ∈ P.heads →
    readVal m ∈ P.headTiles ∨ m.ram.get! vI < 0x80 ∨ m.ram.get! hI &&& 0x0F < lo

/-- **The clause at one instruction** (round 49): the instruction is not the head check's test of the solid tiles -/
def SolidNo (sy : Syms) (m0 : Machine) (m : Machine) : Prop := m.pc ≠ solidAt sy m0

/-- `HeadUse` as a check of one machine -/
def useB (P : Places) (vI hI : Nat) (lo : UInt8) (m : Machine) : Bool :=
  !(m.pc == P.read && P.heads.contains (m.ram.get! P.saveI)) || P.headTiles.contains (readVal m) || decide (m.ram.get! vI < 0x80) ||
    decide (m.ram.get! hI &&& 0x0F < lo)

theorem useB_spec {P : Places} {vI hI : Nat} {lo : UInt8} {m : Machine} (h : useB P vI hI lo m = true) : HeadUse P vI hI lo m := by
  intro hpc hs
  simp only [useB, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, decide_eq_true_eq] at h
  rcases h with ((⟨h | h⟩ | h) | h) | h
  · exact absurd hpc h
  · have h2 : P.heads.contains (m.ram.get! P.saveI) = true := List.contains_iff_mem.2 hs
    rw [h] at h2
    exact absurd h2 (by decide)
  · exact Or.inl (List.contains_iff_mem.1 h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **`ReadH` gives `HeadUse`**: the old head clause asks more -/
theorem of_readH {P : Places} {vI hI : Nat} {lo : UInt8} {m : Machine} (h : ReadH P m) : HeadUse P vI hI lo m :=
  fun hpc hs => Or.inl (h hpc hs)

/-- **What `roomRead` gives, with the walks' facts, gives `HeadUse`**: the buffers hold tiles of the list, with no bit outside the map's, the read is in
them, and the head's cell is free in the map (`ReadTiles.readH_of_free`) -/
theorem of_free {P : Places} {M m : Machine} {vI hI : Nat} {lo : UInt8} (hh : headSub P = true) (ht : TilesIn P m) (hz : ZeroIn P M m) (hi : ReadIn P m)
    (hf : HeadFree P M m) : HeadUse P vI hI lo m :=
  of_readH (readH_of_free hh ht hz hi hf)

/-! ## `SiteOK` without the head clause -/

/-- **The places with no head offsets** (round 49): `SiteOK` for them asks of a read for the head only a tile of the list, as of any read, and the walks'
step gives every tile of the list there (`tilesFor_noHeads`). A walk with these places follows a read for the head into the head check; to use it in the room,
a walk must end its paths at `solidAt` (`SolidNo`), which the walks of `ScreenPage` cannot do yet -/
def noHeads (P : Places) : Places := { P with heads := [] }

/-- the walks' step gives every tile of the list at a read, with no head offsets -/
theorem tilesFor_noHeads (P : Places) (A : TaintRun.AS) : ScreenPage.tilesFor (noHeads P) A = P.tiles := by
  unfold ScreenPage.tilesFor noHeads
  simp

/-- **`SiteOK` is `SiteOK` with no head offsets, and the head clause `ReadH`** -/
theorem siteOK_iff {P : Places} {m : Machine} : ScreenPage.SiteOK P m ↔ ScreenPage.SiteOK (noHeads P) m ∧ ReadH P m := by
  constructor
  · intro h
    refine ⟨⟨h.late, h.reads, fun hpc => ⟨(h.read hpc).1, fun hm => absurd hm List.not_mem_nil⟩, h.erase, h.off, h.xbit⟩, fun hpc hs => (h.read hpc).2 hs⟩
  · rintro ⟨h, hr⟩
    exact ⟨h.late, h.reads, fun hpc => ⟨(h.read hpc).1, fun hs => hr hpc hs⟩, h.erase, h.off, h.xbit⟩

/-- the old hypothesis gives the new one: `SiteOK` gives `SiteOK` with no head offsets -/
theorem siteOK_noHeads {P : Places} {m : Machine} (h : ScreenPage.SiteOK P m) : ScreenPage.SiteOK (noHeads P) m := (siteOK_iff.1 h).1

/-! ## A walk that ends its paths at listed instructions

`ScreenPage.walkS` follows every path of a frame to its end. `walkC stops` ends a path at a state whose instruction is in `stops`. It covers the frame of a
machine none of whose instructions is in `stops` (`frame_of_walkC`): with the places `noHeads P` and `stops = [solidAt]`, a walk of the room asks of a read for
the head only a tile of the list (`SiteOK (noHeads P)`), and `SolidNo` in place of `ReadH`. -/

section
open ScreenPage (CfgS coverS weaken preS clampS stepS SiteOK PlacesOK sim_clamp clamp_k cov_preS s_stepS)
open TaintRun (AS Sim sim_le mem_top)
open PipeEntryRule (trace nxt frame_trace)
open PipeTransition (frame)
open PipeTransitionAll (go)

variable {C : ScreenPage.CfgS} {Fu : Nat} {F : Nat × UInt8} {stops : List UInt16}

/-- `ScreenPage.walkS`, with a path ended at an instruction of `stops` -/
def walkC (stops : List UInt16) (C : CfgS) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => stops.contains A.pc || (preS C.P (clampS C.P A)).all fun A₁ => (stepS C.P C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B =>
      if B.k == A.k then (C.cut.get! (weaken C B).pc.toNat != 0 && coverS C (clampS C.P (weaken C B))) || walkC stops C n (weaken C B)
      else B.k == A.k + 1 && C.fin B

/-- `A` covers `m`, and a walk from `A` succeeds -/
def LiveC (stops : List UInt16) (C : CfgS) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop := Sim C.E F A m ∧ ∃ n, walkC stops C n A = true

theorem cover_liveC (ht : C.t.all (walkC stops C Fu) = true) {B : AS} {m : Machine} (hs : Sim C.E F B m) (h : coverS C B = true) :
    ∃ D, LiveC stops C F D m ∧ D.k = B.k := by
  unfold coverS at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D e
    have hle : B.le D = true := h2
    have hk : D.k = B.k := by
      simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at hle
      exact hle.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.symm
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨D, ⟨sim_le hle hs, Fu, hall⟩, hk⟩
  · cases h2

theorem live_stepC (hO : PlacesOK C.E C.P) (ht : C.t.all (walkC stops C Fu) = true) (hops : C.ops = (TaintRun.aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    {A : AS} {m : Machine} (hl : LiveC stops C F A m) (hh : SiteOK C.P m) (hh2 : SiteOK C.P (go step m).2) (hc : m.pc ∉ stops) :
    (∃ A', LiveC stops C F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot) ∨
    ((go step m).2.frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = A.k + 1 ∧ Sim C.E F B (go step m).2) := by
  obtain ⟨hs, n, hw⟩ := hl
  cases n with
  | zero => simp [walkC] at hw
  | succ n =>
    unfold walkC at hw
    rw [Bool.or_eq_true] at hw
    rcases hw with h | hw0
    · rw [← hs.pc] at h
      exact absurd (List.contains_iff_mem.1 h) hc
    have hs0 := sim_clamp hO.late hs hh.late
    obtain ⟨A₁, hA, hs1, hk1⟩ := cov_preS hO hs0 hh
    obtain ⟨r, hr, hB⟩ := s_stepS hO hops hT hs1 hh
    simp only [List.all_eq_true] at hw0
    have hw2 := hw0 A₁ hA r hr
    have hkA : A₁.k = A.k := by rw [hk1, clamp_k]
    cases r with
    | none => simp at hw2
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      dsimp only at hw2
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        rw [hkA] at k1
        rw [if_pos (by simp [k1])] at hw2
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw2
        have hN : Sim C.E F (weaken C B) (go step m).2 ∧ (weaken C B).k = B.k := by
          unfold weaken
          split
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            have h5 := sim_le hc.2 h1
            refine ⟨h5, ?_⟩
            have hle := hc.2
            simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at hle
            exact hle.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.symm
          · exact ⟨h1, rfl⟩
        rcases hw2 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk⟩ := cover_liveC ht (sim_clamp hO.late hN.1 hh2.late) h3
          exact ⟨D, hD, by rw [hk, clamp_k, hN.2, k1], k2, k3⟩
        · exact ⟨_, ⟨hN.1, n, h3⟩, by rw [hN.2, k1], k2, k3⟩
      · right
        rw [hkA] at k1
        rw [if_neg (by simp [k1])] at hw2
        simp only [Bool.and_eq_true, beq_iff_eq] at hw2
        exact ⟨k2, B, hw2.2, k1, h1⟩

/-- **One frame, with the paths ended at `stops`.** A walk from `S` that succeeds covers the frame of every machine of `S`, for every input, if each instruction
meets `SiteOK` and none is in `stops` -/
theorem frame_of_walkC (hO : PlacesOK C.E C.P) (ht : C.t.all (walkC stops C Fu) = true) (hops : C.ops = (TaintRun.aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    (hp : C.E.pad = TaintRun.AB.top) {S : AS} {m : Machine} {i : UInt8} (hw : walkC stops C Fu S = true) (hs : Sim C.E F S m)
    (hk : ∀ j, SiteOK C.P (trace m i j)) (hc : ∀ j, (trace m i j).pc ∉ stops) :
    (frame m i).frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = S.k + 1 ∧ Sim C.E F B (frame m i) := by
  have hs0 : Sim C.E F S { m with pad := smbToPad i } := { hs with pad := by rw [hp]; exact mem_top _ }
  have key : ∀ j, (∃ A, LiveC stops C F A (trace m i j) ∧ A.k = S.k ∧ (trace m i j).frame = m.frame ∧ m.fdot + 3 * j ≤ (trace m i j).fdot) ∨
      ((trace m i j).frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = S.k + 1 ∧ Sim C.E F B (trace m i j)) := by
    intro j
    induction j with
    | zero => exact Or.inl ⟨S, ⟨hs0, Fu, hw⟩, rfl, rfl, Nat.le_refl _⟩
    | succ j ih =>
      have e : trace m i (j + 1) = nxt (m.frame + 1) (trace m i j) := rfl
      rcases ih with ⟨A, h1, h2, h3, h4⟩ | ⟨h1, B, h2, h3, h4⟩
      · have hh := h1.1.halted
        have hc' : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by
          simp [h3, hh]
        have e2 : trace m i (j + 1) = (go step (trace m i j)).2 := by
          rw [e]
          simp only [nxt, if_neg hc']
        have hh2 := hk (j + 1)
        rw [e2] at hh2 ⊢
        rcases live_stepC hO ht hops hT h1 (hk j) hh2 (hc j) with ⟨A', a1, a2, a3, a4⟩ | ⟨a1, B, a2, a3, a4⟩
        · exact Or.inl ⟨A', a1, by rw [a2, h2], by rw [a3, h3], by omega⟩
        · exact Or.inr ⟨by rw [a1, h3], B, a2, by rw [a3, h2], a4⟩
      · have hc' : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by
          simp [h1]
        have e2 : trace m i (j + 1) = trace m i j := by
          rw [e]
          simp only [nxt, if_pos hc']
        rw [e2]
        exact Or.inr ⟨h1, B, h2, h3, h4⟩
  rw [frame_trace]
  rcases key fuelPerFrame with ⟨A, h1, _, _, h4⟩ | ⟨h1, B, h2, h3, h4⟩
  · exfalso
    have a1 := h1.1.hi
    have a2 := h1.1.lim
    have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
    omega
  · exact ⟨h1, B, h2, h3, h4⟩

end

/-! ## The room's frames with the cut

`ScreenPage.roomCheck`'s walk, with the places `noHeads (placesR …)` and the paths ended at `solidAt`: `roomCheckC`. Its facts give the room's frames in the
room's condition from `SiteOK` with no head clause and `SolidNo`, in place of `SiteOK` (`room_leavesC`, `room_runC`). -/

section
open ScreenPage (Places Aids SearchS CfgS RoomOK RoomCond Leaves PlacesOK MaskOK placesOK placesOK_spec maskOK maskOK_spec startsR routeS preS clampS stepS
  finR fuelS sim_of_room room_of_end knownOf placesR envR refR aidsOf entryW Room SiteOK)
open TaintRun (AS Sim AB Env AM aRows sim_known)
open PipeEntryRule (trace)
open PipeTransition (frame)

/-- the search of `ScreenPage.runS`, with a path that comes to an instruction of `stops` ended there (no part of the proof) -/
partial def runSC (P : Places) (Z : Aids) (E : Env) (ops : Array (AM Unit)) (stops : List UInt16) (X0 : SearchS) (A0 : AS) : SearchS := Id.run do
  let mut X := X0
  let mut cur := A0
  let mut run := 0
  while true do
    if stops.contains cur.pc then break
    let rs := (preS P (clampS P cur)).flatMap (stepS P E ops)
    X := { X with steps := X.steps + rs.length, forks := X.forks + (rs.length - 1) }
    if rs.any (·.isNone) then
      X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some cur }
    let good := rs.filterMap id
    match good with
    | [b] =>
      if b.k == cur.k && (X.leaders[b.pc.toNat]?).isNone && run < 256 && (Z.norm b).pc == b.pc && !Z.cutAY.contains b.pc && !Z.cutX.contains b.pc &&
          !Z.regs.contains b.pc && !Z.ends.contains b.pc && b.pc != Z.colEnd && !stops.contains b.pc &&
          (b.pc.toNat == cur.pc.toNat + 1 || b.pc.toNat == cur.pc.toNat + 2 || b.pc.toNat == cur.pc.toNat + 3) then
        cur := b
        run := run + 1
        continue
      else pure ()
    | _ => pure ()
    for b in good do
      if b.k != cur.k then X := { X with ends := X.ends.push b }
      else
        X := { X with leaders := X.leaders.insert b.pc.toNat () }
        X := routeS P Z E X b
    break
  return X

/-- `ScreenPage.searchOf` with `runSC` (no part of the proof) -/
partial def searchSC (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (stops : List UInt16) : SearchS := Id.run do
  let ops := (aRows E).toArray
  let mut X : SearchS := (startsR r K).foldl (routeS P Z E) {}
  while true do
    match X.pending.minEntry? with
    | none => break
    | some (q, A) =>
      let k := Z.key E A
      X := { X with pending := X.pending.erase q, pendKey := X.pendKey.erase k }
      X := runSC P Z E ops stops X A
  return X

/-- `ScreenPage.cfgOf` from `searchSC` -/
def cfgOfC (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (W : List (Machine × List (Nat × UInt8))) (stops : List UInt16) : CfgS :=
  let X := searchSC P Z E r K stops
  let tab := X.done.toList.filter fun q => X.arr.getD q.1 0 ≥ 2
  let q := tab.foldl (fun (acc : Array AS × Std.HashMap Nat (List Nat) × ByteArray) e =>
      match acc with
      | (arr, hm, ba) =>
        let i := arr.size
        let l := hm.getD e.1 []
        (arr.push e.2, hm.insert e.1 (i :: l), ba.set! e.2.pc.toNat 1))
    (#[], ({} : Std.HashMap Nat (List Nat)), ByteArray.mk (Array.replicate 65536 0))
  let at0 := (Z.regs ++ Z.ends ++ Z.cutAY ++ Z.cutX ++ [Z.colEnd]).foldl (fun b a => b.set! a.toNat 1) (ByteArray.mk (Array.replicate 65536 0))
  { E, ops := (aRows E).toArray, P, fin := finR P r K W, t := q.1, key := Z.key E, idx := q.2.1, cut := q.2.2, norm := Z.norm, normAt := at0 }

/-- `ScreenPage.RoomOK` with `walkC` -/
structure RoomOKC (E : Env) (P : Places) (r : Machine) (K : List (Nat × UInt8)) (W : List (Machine × List (Nat × UInt8))) (stops : List UInt16) (C : CfgS)
    (Fu : Nat) : Prop where
  places : PlacesOK E P
  pad : E.pad = AB.top
  mask : MaskOK r K
  masks : ∀ w ∈ W, MaskOK w.1 w.2
  env : C.E = E
  pl : C.P = P
  ops : C.ops = (aRows C.E).toArray
  fin : C.fin = finR P r K W
  table : C.t.all (walkC stops C Fu) = true
  starts : ∀ S ∈ startsR r K, walkC stops C Fu S = true

/-- `ScreenPage.walkCheck` with `walkC` -/
def walkCheckC (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (W : List (Machine × List (Nat × UInt8))) (stops : List UInt16) : Bool :=
  let C := cfgOfC P Z E r K W stops
  placesOK E P && E.pad.v == 0 && E.pad.k == 0 && maskOK r K && W.all (fun w => maskOK w.1 w.2) && C.t.all (walkC stops C fuelS) &&
    (startsR r K).all (walkC stops C fuelS)

theorem roomOKC_of_check {P : Places} {Z : Aids} {E : Env} {r : Machine} {K : List (Nat × UInt8)} {W : List (Machine × List (Nat × UInt8))} {stops : List UInt16}
    (h : walkCheckC P Z E r K W stops = true) : RoomOKC E P r K W stops (cfgOfC P Z E r K W stops) fuelS := by
  simp only [walkCheckC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h3'⟩, h4⟩, h5⟩ := h
  have hp : E.pad = AB.top := by
    show E.pad = ⟨0, 0⟩
    cases hq : E.pad
    rw [hq] at h2 h2'
    simp only at h2 h2'
    rw [h2, h2']
  exact ⟨placesOK_spec h1, hp, maskOK_spec h3, fun w hw => maskOK_spec (h3' w hw), rfl, rfl, rfl, rfl, h4, h5⟩

/-- **One frame in the room**, as `ScreenPage.room_step`, with no instruction in `stops` -/
theorem room_stepC {E : Env} {P : Places} {r : Machine} {K : List (Nat × UInt8)} {W : List (Machine × List (Nat × UInt8))} {stops : List UInt16} {C : CfgS}
    {Fu : Nat} (h : RoomOKC E P r K W stops C Fu) {m : Machine} {i : UInt8} (hm : RoomCond E r K m) (hk : ∀ j, SiteOK P (trace m i j))
    (hc : ∀ j, (trace m i j).pc ∉ stops) : RoomCond E r K (frame m i) ∨ Leaves E P r W (frame m i) := by
  obtain ⟨S, hS, hs⟩ := sim_of_room (F := (m.frame, 2)) h.mask h.pad hm rfl
  have hO : PlacesOK C.E C.P := by rw [h.env, h.pl]; exact h.places
  have hw := h.starts S hS
  have hs' : Sim C.E (m.frame, 2) S m := by rw [h.env]; exact hs
  obtain ⟨_, B, h2, _, h4⟩ := frame_of_walkC (i := i) hO h.table h.ops (show 2 ≤ (2 : UInt8).toNat by decide) (by rw [h.env]; exact h.pad) hw hs'
    (by rw [h.pl]; exact hk) hc
  rw [h.env] at h4
  rw [h.fin] at h2
  unfold finR at h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true] at h2
  rcases h2 with h2 | ⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩
  · left
    exact room_of_end h.mask h4 h2
  · right
    have e := PipeEntryRule.known_eq a4 (h4.ram _ a3)
    refine ⟨sim_known h4 a1, sim_known h4 a2, ?_, ?_, ?_⟩
    · rw [e]
      exact a5
    · intro hq
      rw [e] at hq
      rcases a6 with a7 | a7
      · exact absurd hq a7
      · exact sim_known h4 a7.1
    · intro hq w hw
      rw [e] at hq
      rcases a6 with a7 | a7
      · exact absurd hq a7
      · exact room_of_end (h.masks w hw) h4 (a7.2 w hw)

/-- **Every frame from the start in the room up to the entry**, as `ScreenPage.room_leaves`, with no instruction of these frames in `stops` -/
theorem room_leavesC {E : Env} {P : Places} {r : Machine} {K : List (Nat × UInt8)} {W : List (Machine × List (Nat × UInt8))} {stops : List UInt16} {C : CfgS}
    {Fu : Nat} (h : RoomOKC E P r K W stops C Fu) (hrt : (P.rtI, (0xFF : UInt8)) ∈ K) (hne : r.ram.get! P.rtI ≠ P.eng)
    {seq : Nat → Machine} {inp : Nat → UInt8} (next : ∀ n, seq (n + 1) = frame (seq n) (inp n)) {c e : Nat} (hce : c ≤ e)
    (h0 : RoomCond E r K (seq c))
    (hs : ∀ n, c ≤ n → n < e → ∀ j, SiteOK P (trace (seq n) (inp n) j))
    (hc : ∀ n, c ≤ n → n < e → ∀ j, (trace (seq n) (inp n) j).pc ∉ stops)
    (hr : ∀ n, c ≤ n → n < e → (seq n).ram.get! P.rtI = r.ram.get! P.rtI)
    (he : (seq e).ram.get! P.rtI = P.eng) :
    (∀ n, c ≤ n → n < e → RoomCond E r K (seq n)) ∧ Leaves E P r W (seq e) := by
  have rtOf : ∀ {m : Machine}, RoomCond E r K m → m.ram.get! P.rtI = r.ram.get! P.rtI := by
    intro m hm
    exact ScreenPage.byte_of_ff (hm.bytes _ hrt)
  have key : ∀ d, c + d ≤ e → RoomCond E r K (seq (c + d)) ∨ (c + d = e ∧ Leaves E P r W (seq e)) := by
    intro d
    induction d with
    | zero => exact fun _ => Or.inl h0
    | succ d ih =>
      intro hd
      have e1 : c + (d + 1) = c + d + 1 := rfl
      rcases ih (by omega) with h1 | ⟨h1, _⟩
      · have h2 := room_stepC h h1 (hs (c + d) (by omega) (by omega)) (hc (c + d) (by omega) (by omega))
        rw [← next, ← e1] at h2
        rcases h2 with h3 | h3
        · exact Or.inl h3
        · right
          by_cases h4 : c + (d + 1) = e
          · exact ⟨h4, by rw [← h4]; exact h3⟩
          · exfalso
            exact h3.other (hr (c + (d + 1)) (by omega) (by omega))
      · omega
  constructor
  · intro n h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, n = c + d := ⟨n - c, by omega⟩
    rcases key d (by omega) with h3 | ⟨h3, _⟩
    · exact h3
    · omega
  · obtain ⟨d, hd⟩ : ∃ d, e = c + d := ⟨e - c, by omega⟩
    rcases key d (by omega) with h3 | ⟨_, h3⟩
    · exfalso
      rw [← hd] at h3
      have := rtOf h3
      rw [he] at this
      exact hne this.symm
    · exact h3

variable {sy : Syms} {nm : PipeTransitionAll.Names} {m0 : Machine} {A : Nat} {V : List (Machine × List Nat)}

/-- **The check on the ROM**, as `ScreenPage.roomCheck`, with the places `noHeads (placesR …)` and the paths ended at `solidAt` -/
def roomCheckC (sy : Syms) (nm : PipeTransitionAll.Names) (m0 : Machine) (A : Nat) (V : List (Machine × List Nat)) : Bool :=
  let P := noHeads (placesR sy nm m0)
  let r := refR m0
  let K := knownOf nm
  walkCheckC P (aidsOf sy nm m0) (envR sy nm m0) r K (entryW nm V) [solidAt sy m0] &&
    K.contains (P.rtI, 0xFF) && K.contains (P.pageI, 0xFF) && K.contains (P.lockI, 0xFF) &&
    r.ram.get! P.rtI != P.eng && r.ram.get! P.pageI == 0 && r.ram.get! P.lockI != 0 && decide (A ≤ P.long.toNat)

/-- what the check gives -/
structure RoomFactsC (sy : Syms) (nm : PipeTransitionAll.Names) (m0 : Machine) (A : Nat) (V : List (Machine × List Nat)) : Prop where
  ok : RoomOKC (envR sy nm m0) (noHeads (placesR sy nm m0)) (refR m0) (knownOf nm) (entryW nm V) [solidAt sy m0]
    (cfgOfC (noHeads (placesR sy nm m0)) (aidsOf sy nm m0) (envR sy nm m0) (refR m0) (knownOf nm) (entryW nm V) [solidAt sy m0]) fuelS
  rt : ((placesR sy nm m0).rtI, (0xFF : UInt8)) ∈ knownOf nm
  page : ((placesR sy nm m0).pageI, (0xFF : UInt8)) ∈ knownOf nm
  lock : ((placesR sy nm m0).lockI, (0xFF : UInt8)) ∈ knownOf nm
  ne : (refR m0).ram.get! (placesR sy nm m0).rtI ≠ (placesR sy nm m0).eng
  page0 : (refR m0).ram.get! (placesR sy nm m0).pageI = 0
  lock1 : (refR m0).ram.get! (placesR sy nm m0).lockI ≠ 0
  long : A ≤ (placesR sy nm m0).long.toNat

theorem roomFactsC_of_check (h : roomCheckC sy nm m0 A V = true) : RoomFactsC sy nm m0 A V := by
  simp only [roomCheckC, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨roomOKC_of_check h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The room's frames, with no head clause and the cut.** As `ScreenPage.room_run` with `RoomRun`'s fields, but each instruction of the room's frames
meets `SiteOK` with no head offsets and `SolidNo`, in place of `SiteOK`: every frame before the entry starts in the room's condition, and at the entry the
timer is the long one and the page and the lock are the reference's -/
theorem room_runC (h : RoomFactsC sy nm m0 A V) {seq : Nat → Machine} {inp : Nat → UInt8} (next : ∀ n, seq (n + 1) = frame (seq n) (inp n)) {c e : Nat}
    (order : c ≤ e) (start : Room sy nm m0 (seq c))
    (sites : ∀ n, c ≤ n → n < e → ∀ j, SiteOK (noHeads (placesR sy nm m0)) (trace (seq n) (inp n) j))
    (solid : ∀ n, c ≤ n → n < e → ∀ j, SolidNo sy m0 (trace (seq n) (inp n) j))
    (stay : ∀ n, c ≤ n → n < e → (seq n).ram.get! (placesR sy nm m0).rtI = (refR m0).ram.get! (placesR sy nm m0).rtI)
    (enter : (seq e).ram.get! (placesR sy nm m0).rtI = (placesR sy nm m0).eng) :
    (∀ n, c ≤ n → n < e → Room sy nm m0 (seq n)) ∧ (seq e).ram.get! (placesR sy nm m0).timerI = (placesR sy nm m0).long ∧
      (seq e).ram.get! (placesR sy nm m0).pageI = (refR m0).ram.get! (placesR sy nm m0).pageI ∧
      (seq e).ram.get! (placesR sy nm m0).lockI = (refR m0).ram.get! (placesR sy nm m0).lockI := by
  have hc : ∀ n, c ≤ n → n < e → ∀ j, (trace (seq n) (inp n) j).pc ∉ [solidAt sy m0] := fun n a b j hm =>
    solid n a b j (List.mem_singleton.1 hm)
  obtain ⟨h1, h3⟩ := room_leavesC h.ok h.rt h.ne next order start sites hc stay enter
  exact ⟨h1, h3.long enter, h3.page, h3.lock⟩

end

/-! ## Part c's walk of the room's map with the cut

`RoomMap.walkT` (the walk of the room's map: the side pipe's tiles, `Clean`, no state at the guard's cuts `PipeWrites.headAt` and `SideFrame.bumpAt`), with
the paths ended at listed instructions: `walkTC`. With the places `noHeads (placesR …)` and the cut at `solidAt` it gives `RoomMap.head_of_rows` and
`RoomMap.bump_of_rows` from `SiteOK` with no head clause and `SolidNo` (`head_of_rowsC`, `bump_of_rowsC`). -/

section
open ScreenPage (Places Aids SearchS CfgS RoomCond PlacesOK MaskOK placesOK_spec maskOK maskOK_spec startsR routeS preS clampS fuelS sim_of_room room_of_end
  knownOf placesR envR envOf refR aidsOf SiteOK weaken coverS sim_clamp clamp_k cov_preS)
open RoomMap (tilesB cleanS stepT finT s_stepT tiles_of_sim clean_of_sim CleanFacts cleanFacts_of cleanFactsB knownT spotsT roomGB mapRef bufK scrK
  start_of_rows clean_of_GB)
open PoleEntryRule (Spots AtRead TilesOK)
open TaintRun (AS Sim AB Env AM aRows sim_le mem_top)
open PipeEntryRule (trace nxt frame_trace)
open PipeTransition (frame)
open PipeTransitionAll (go Names)

variable {Q : Spots} {G : PipeWrites.Guard} {C : CfgS} {Fu : Nat} {F : Nat × UInt8} {stops : List UInt16}

/-- `RoomMap.walkT`, with a path ended at an instruction of `stops` -/
def walkTC (Q : Spots) (G : PipeWrites.Guard) (stops : List UInt16) (C : CfgS) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => stops.contains A.pc || (tilesB Q A && cleanS G C.P C.E A && !G.cuts.contains A.pc && (preS C.P (clampS C.P A)).all fun A₁ =>
    (stepT C.P C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B =>
      if B.k == A.k then (C.cut.get! (weaken C B).pc.toNat != 0 && coverS C (clampS C.P (weaken C B))) || walkTC Q G stops C n (weaken C B)
      else B.k == A.k + 1 && C.fin B)

def LiveTC (Q : Spots) (G : PipeWrites.Guard) (stops : List UInt16) (C : CfgS) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ ∃ n, walkTC Q G stops C n A = true

/-- a state of a walk that succeeds, at no instruction of `stops`, meets the checks of `RoomMap.walkT` on one state -/
theorem one_of_walkTC {n : Nat} {A : AS} (h : walkTC Q G stops C n A = true) (hc : A.pc ∉ stops) :
    tilesB Q A = true ∧ cleanS G C.P C.E A = true ∧ A.pc ∉ G.cuts := by
  cases n with
  | zero => simp [walkTC] at h
  | succ n =>
    unfold walkTC at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd (List.contains_iff_mem.1 h) hc
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1.1.1, h.1.1.2, fun hm => ?_⟩
    have h2 := h.1.2
    simp at h2
    exact h2 hm

theorem cover_liveTC (ht : C.t.all (walkTC Q G stops C Fu) = true) {B : AS} {m : Machine} (hs : Sim C.E F B m) (h : coverS C B = true) :
    ∃ D, LiveTC Q G stops C F D m ∧ D.k = B.k := by
  unfold coverS at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D e
    have hle : B.le D = true := h2
    have hk : D.k = B.k := by
      simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at hle
      exact hle.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.symm
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨D, ⟨sim_le hle hs, Fu, hall⟩, hk⟩
  · cases h2

theorem live_stepTC (hO : PlacesOK C.E C.P) (ht : C.t.all (walkTC Q G stops C Fu) = true) (hops : C.ops = (aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    {A : AS} {m : Machine} (hl : LiveTC Q G stops C F A m) (hh : SiteOK C.P m) (hh2 : SiteOK C.P (go step m).2) (hc : m.pc ∉ stops) :
    (∃ A', LiveTC Q G stops C F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot) ∨
    ((go step m).2.frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = A.k + 1 ∧ Sim C.E F B (go step m).2) := by
  obtain ⟨hs, n, hw⟩ := hl
  cases n with
  | zero => simp [walkTC] at hw
  | succ n =>
    unfold walkTC at hw
    rw [Bool.or_eq_true] at hw
    rcases hw with h | hw
    · rw [← hs.pc] at h
      exact absurd (List.contains_iff_mem.1 h) hc
    have hs0 := sim_clamp hO.late hs hh.late
    obtain ⟨A₁, hA, hs1, hk1⟩ := cov_preS hO hs0 hh
    obtain ⟨r, hr, hB⟩ := s_stepT hO hops hT hs1 hh
    simp only [List.all_eq_true, Bool.and_eq_true] at hw
    have hw2 := hw.2 A₁ hA r hr
    have hkA : A₁.k = A.k := by rw [hk1, clamp_k]
    cases r with
    | none => simp at hw2
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      dsimp only at hw2
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        rw [hkA] at k1
        rw [if_pos (by simp [k1])] at hw2
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw2
        have hN : Sim C.E F (weaken C B) (go step m).2 ∧ (weaken C B).k = B.k := by
          unfold weaken
          split
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            have h5 := sim_le hc.2 h1
            refine ⟨h5, ?_⟩
            have hle := hc.2
            simp only [AS.le, Bool.and_eq_true, beq_iff_eq] at hle
            exact hle.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2.symm
          · exact ⟨h1, rfl⟩
        rcases hw2 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hk⟩ := cover_liveTC ht (sim_clamp hO.late hN.1 hh2.late) h3
          exact ⟨D, hD, by rw [hk, clamp_k, hN.2, k1], k2, k3⟩
        · exact ⟨_, ⟨hN.1, n, h3⟩, by rw [hN.2, k1], k2, k3⟩
      · right
        rw [hkA] at k1
        rw [if_neg (by simp [k1])] at hw2
        simp only [Bool.and_eq_true, beq_iff_eq] at hw2
        exact ⟨k2, B, hw2.2, k1, h1⟩

/-- **One frame**, as `RoomMap.frame_of_walkT`, with no instruction in `stops` -/
theorem frame_of_walkTC (hO : PlacesOK C.E C.P) (ht : C.t.all (walkTC Q G stops C Fu) = true) (hops : C.ops = (aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    (hp : C.E.pad = AB.top) (hfin : ∀ B, C.fin B = true → tilesB Q B = true ∧ cleanS G C.P C.E B = true ∧ B.pc ∉ G.cuts) (hG : CleanFacts G C.P)
    (hQ : Q.pg = 0) (hbuf : Q.bufLo + Q.bufBytes ≤ 2048)
    {S : AS} {m : Machine} {i : UInt8} (hw : walkTC Q G stops C Fu S = true) (hs : Sim C.E F S m) (hk : ∀ j, SiteOK C.P (trace m i j))
    (hc : ∀ j, (trace m i j).pc ∉ stops) :
    ((frame m i).frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = S.k + 1 ∧ Sim C.E F B (frame m i)) ∧
    (∀ j, AtRead Q (trace m i j) → TilesOK Q (trace m i j)) ∧ (∀ j, PipeWrites.Clean G (trace m i j)) ∧ ∀ j, (trace m i j).pc ∉ G.cuts := by
  have hs0 : Sim C.E F S { m with pad := smbToPad i } := { hs with pad := by rw [hp]; exact mem_top _ }
  have key : ∀ j, (∃ A, LiveTC Q G stops C F A (trace m i j) ∧ A.k = S.k ∧ (trace m i j).frame = m.frame ∧ m.fdot + 3 * j ≤ (trace m i j).fdot) ∨
      ((trace m i j).frame = m.frame + 1 ∧ ∃ B, C.fin B = true ∧ B.k = S.k + 1 ∧ Sim C.E F B (trace m i j)) := by
    intro j
    induction j with
    | zero => exact Or.inl ⟨S, ⟨hs0, Fu, hw⟩, rfl, rfl, Nat.le_refl _⟩
    | succ j ih =>
      have e : trace m i (j + 1) = nxt (m.frame + 1) (trace m i j) := rfl
      rcases ih with ⟨A, h1, h2, h3, h4⟩ | ⟨h1, B, h2, h3, h4⟩
      · have hh := h1.1.halted
        have hc' : ¬ (((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true) := by
          simp [h3, hh]
        have e2 : trace m i (j + 1) = (go step (trace m i j)).2 := by
          rw [e]
          simp only [nxt, if_neg hc']
        have hh2 := hk (j + 1)
        rw [e2] at hh2 ⊢
        rcases live_stepTC hO ht hops hT h1 (hk j) hh2 (hc j) with ⟨A', a1, a2, a3, a4⟩ | ⟨a1, B, a2, a3, a4⟩
        · exact Or.inl ⟨A', a1, by rw [a2, h2], by rw [a3, h3], by omega⟩
        · exact Or.inr ⟨by rw [a1, h3], B, a2, by rw [a3, h2], a4⟩
      · have hc' : ((trace m i j).frame ≥ m.frame + 1 || (trace m i j).halted) = true := by
          simp [h1]
        have e2 : trace m i (j + 1) = trace m i j := by
          rw [e]
          simp only [nxt, if_pos hc']
        rw [e2]
        exact Or.inr ⟨h1, B, h2, h3, h4⟩
  have one : ∀ j, (∃ A, Sim C.E F A (trace m i j) ∧ tilesB Q A = true ∧ cleanS G C.P C.E A = true ∧ A.pc ∉ G.cuts) := by
    intro j
    rcases key j with ⟨A, ⟨h1, n, h2⟩, _⟩ | ⟨_, B, h2, _, h4⟩
    · have hA : A.pc ∉ stops := by rw [← h1.pc]; exact hc j
      exact ⟨A, h1, one_of_walkTC h2 hA⟩
    · exact ⟨B, h4, hfin B h2⟩
  refine ⟨?_, fun j hr => ?_, fun j => ?_, fun j => ?_⟩
  · rw [frame_trace]
    rcases key fuelPerFrame with ⟨A, h1, _, _, h4⟩ | ⟨h1, B, h2, h3, h4⟩
    · exfalso
      have a1 := h1.1.hi
      have a2 := h1.1.lim
      have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
      omega
    · exact ⟨h1, B, h2, h3, h4⟩
  · obtain ⟨A, h1, h2, _, _⟩ := one j
    exact tiles_of_sim hQ hbuf h1 h2 hr
  · obtain ⟨A, h1, _, h2, _⟩ := one j
    exact clean_of_sim hO hG h1 h2 (hk j)
  · obtain ⟨A, h1, _, _, h2⟩ := one j
    rw [h1.pc]
    exact h2

/-- `RoomMap.RoomOKT` with `walkTC` -/
structure RoomOKTC (Q : Spots) (G : PipeWrites.Guard) (E : Env) (P : Places) (r : Machine) (K : List (Nat × UInt8)) (stops : List UInt16) (C : CfgS)
    (Fu : Nat) : Prop where
  places : PlacesOK E P
  pad : E.pad = AB.top
  mask : MaskOK r K
  env : C.E = E
  pl : C.P = P
  ops : C.ops = (aRows C.E).toArray
  fin : C.fin = finT Q G E P r K
  table : C.t.all (walkTC Q G stops C Fu) = true
  starts : ∀ S ∈ startsR r K, walkTC Q G stops C Fu S = true
  clean : CleanFacts G P
  pg : Q.pg = 0
  buf : Q.bufLo + Q.bufBytes ≤ 2048

section
variable {E : Env} {P : Places} {r : Machine} {K : List (Nat × UInt8)}

/-- **One frame in the room**, as `RoomMap.room_stepT`, with no instruction in `stops` -/
theorem room_stepTC (h : RoomOKTC Q G E P r K stops C Fu) {m : Machine} {i : UInt8} (hm : RoomCond E r K m) (hk : ∀ j, SiteOK P (trace m i j))
    (hc : ∀ j, (trace m i j).pc ∉ stops) :
    (RoomCond E r K (frame m i) ∨ (frame m i).ram.get! P.rtI ≠ r.ram.get! P.rtI) ∧ (∀ j, AtRead Q (trace m i j) → TilesOK Q (trace m i j)) ∧
    (∀ j, PipeWrites.Clean G (trace m i j)) ∧ ∀ j, (trace m i j).pc ∉ G.cuts := by
  obtain ⟨S, hS, hs⟩ := sim_of_room (F := (m.frame, 2)) h.mask h.pad hm rfl
  have hO : PlacesOK C.E C.P := by rw [h.env, h.pl]; exact h.places
  have hw := h.starts S hS
  have hs' : Sim C.E (m.frame, 2) S m := by rw [h.env]; exact hs
  have hfin : ∀ B, C.fin B = true → tilesB Q B = true ∧ cleanS G C.P C.E B = true ∧ B.pc ∉ G.cuts := by
    intro B hB
    rw [h.fin] at hB
    simp only [finT, Bool.and_eq_true] at hB
    rw [h.env, h.pl]
    refine ⟨hB.1.1.1, hB.1.1.2, fun hm => ?_⟩
    have h2 := hB.1.2
    simp at h2
    exact h2 hm
  have hG : CleanFacts G C.P := by rw [h.pl]; exact h.clean
  obtain ⟨⟨_, B, h2, _, h4⟩, ht, hcl, hcu⟩ := frame_of_walkTC (i := i) hO h.table h.ops (show 2 ≤ (2 : UInt8).toNat by decide) (by rw [h.env]; exact h.pad)
    hfin hG h.pg h.buf hw hs' (by rw [h.pl]; exact hk) hc
  refine ⟨?_, ht, hcl, hcu⟩
  rw [h.env] at h4
  rw [h.fin] at h2
  simp only [finT, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h2
  rcases h2.2 with h3 | ⟨⟨a1, a2⟩, a3⟩
  · left
    exact room_of_end h.mask h4 h3
  · right
    have e := PipeEntryRule.known_eq a2 (h4.ram _ a1)
    rw [e]
    exact a3

/-- **Every frame from the first control in the room to the entry**, as `RoomMap.map_run`, with no instruction of these frames in `stops`; with `Clean`
and no place of the guard's cuts on every instruction -/
theorem map_runTC (h : RoomOKTC Q G E P r K stops C Fu) {seq : Nat → Machine} {inp : Nat → UInt8} (next : ∀ n, seq (n + 1) = frame (seq n) (inp n))
    {c e : Nat} (h0 : RoomCond E r K (seq c))
    (hs : ∀ n, c ≤ n → n < e → ∀ j, SiteOK P (trace (seq n) (inp n) j))
    (hc : ∀ n, c ≤ n → n < e → ∀ j, (trace (seq n) (inp n) j).pc ∉ stops)
    (hr : ∀ n, c ≤ n → n < e → (seq n).ram.get! P.rtI = r.ram.get! P.rtI) :
    (∀ n, c ≤ n → n < e → RoomCond E r K (seq n)) ∧
    (∀ n, c ≤ n → n < e → ∀ j, AtRead Q (trace (seq n) (inp n) j) → TilesOK Q (trace (seq n) (inp n) j)) ∧
    (∀ n, c ≤ n → n < e → ∀ j, PipeWrites.Clean G (trace (seq n) (inp n) j)) ∧
    ∀ n, c ≤ n → n < e → ∀ j, (trace (seq n) (inp n) j).pc ∉ G.cuts := by
  have key : ∀ d, c + d < e → RoomCond E r K (seq (c + d)) := by
    intro d
    induction d with
    | zero => exact fun _ => h0
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := (room_stepTC h h1 (hs (c + d) (by omega) (by omega)) (hc (c + d) (by omega) (by omega))).1
      rw [← next] at h2
      rcases h2 with h3 | h3
      · exact h3
      · exact absurd (hr (c + d + 1) (by omega) hd) h3
  have hall : ∀ n, c ≤ n → n < e → RoomCond E r K (seq n) := by
    intro n h1 h2
    obtain ⟨d, rfl⟩ : ∃ d, n = c + d := ⟨n - c, by omega⟩
    exact key d h2
  exact ⟨hall, fun n h1 h2 => (room_stepTC h (hall n h1 h2) (hs n h1 h2) (hc n h1 h2)).2.1,
    fun n h1 h2 => (room_stepTC h (hall n h1 h2) (hs n h1 h2) (hc n h1 h2)).2.2.1,
    fun n h1 h2 => (room_stepTC h (hall n h1 h2) (hs n h1 h2) (hc n h1 h2)).2.2.2⟩
end

/-- `RoomMap.runT` with a path that comes to an instruction of `stops` ended there (no part of the proof) -/
partial def runTC (P : Places) (Z : Aids) (E : Env) (ops : Array (AM Unit)) (stops : List UInt16) (X0 : SearchS) (A0 : AS) : SearchS := Id.run do
  let mut X := X0
  let mut cur := A0
  let mut run := 0
  while true do
    if stops.contains cur.pc then break
    let rs := (preS P (clampS P cur)).flatMap (stepT P E ops)
    X := { X with steps := X.steps + rs.length, forks := X.forks + (rs.length - 1) }
    if rs.any (·.isNone) then
      X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some cur }
    let good := rs.filterMap id
    match good with
    | [b] =>
      if b.k == cur.k && (X.leaders[b.pc.toNat]?).isNone && run < 256 && (Z.norm b).pc == b.pc && !Z.cutAY.contains b.pc && !Z.cutX.contains b.pc &&
          !Z.regs.contains b.pc && !Z.ends.contains b.pc && b.pc != Z.colEnd && !stops.contains b.pc &&
          (b.pc.toNat == cur.pc.toNat + 1 || b.pc.toNat == cur.pc.toNat + 2 || b.pc.toNat == cur.pc.toNat + 3) then
        cur := b
        run := run + 1
        continue
      else pure ()
    | _ => pure ()
    for b in good do
      if b.k != cur.k then X := { X with ends := X.ends.push b }
      else
        X := { X with leaders := X.leaders.insert b.pc.toNat () }
        X := routeS P Z E X b
    break
  return X

/-- `RoomMap.searchOfT` with `runTC` (no part of the proof) -/
partial def searchTC (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (stops : List UInt16) : SearchS := Id.run do
  let ops := (aRows E).toArray
  let mut X : SearchS := (startsR r K).foldl (routeS P Z E) {}
  while true do
    match X.pending.minEntry? with
    | none => break
    | some (q, A) =>
      let k := Z.key E A
      X := { X with pending := X.pending.erase q, pendKey := X.pendKey.erase k }
      X := runTC P Z E ops stops X A
  return X

/-- `RoomMap.cfgOfT` from `searchTC` -/
def cfgOfTC (Q : Spots) (G : PipeWrites.Guard) (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (stops : List UInt16) : CfgS :=
  let X := searchTC P Z E r K stops
  let tab := X.done.toList.filter fun q => X.arr.getD q.1 0 ≥ 2
  let q := tab.foldl (fun (acc : Array AS × Std.HashMap Nat (List Nat) × ByteArray) e =>
      (acc.1.push e.2, acc.2.1.insert e.1 (acc.1.size :: acc.2.1.getD e.1 []), acc.2.2.set! e.2.pc.toNat 1))
    (#[], ({} : Std.HashMap Nat (List Nat)), ByteArray.mk (Array.replicate 65536 0))
  let at0 := (Z.regs ++ Z.ends ++ Z.cutAY ++ Z.cutX ++ [Z.colEnd]).foldl (fun b a => b.set! a.toNat 1) (ByteArray.mk (Array.replicate 65536 0))
  { E, ops := (aRows E).toArray, P, fin := finT Q G E P r K, t := q.1, key := Z.key E, idx := q.2.1, cut := q.2.2, norm := Z.norm, normAt := at0 }

/-- `RoomMap.walkCheckT` with `walkTC` -/
def walkCheckTC (Q : Spots) (G : PipeWrites.Guard) (P : Places) (Z : Aids) (E : Env) (r : Machine) (K : List (Nat × UInt8)) (stops : List UInt16) : Bool :=
  let C := cfgOfTC Q G P Z E r K stops
  ScreenPage.placesOK E P && E.pad.v == 0 && E.pad.k == 0 && maskOK r K && C.t.all (walkTC Q G stops C fuelS) &&
    (startsR r K).all (walkTC Q G stops C fuelS) && cleanFactsB G P

theorem roomOKTC_of_check {P : Places} {Z : Aids} {E : Env} {r : Machine} {K : List (Nat × UInt8)} (h : walkCheckTC Q G P Z E r K stops = true)
    (hpg : Q.pg = 0) (hb : Q.bufLo + Q.bufBytes ≤ 2048) : RoomOKTC Q G E P r K stops (cfgOfTC Q G P Z E r K stops) fuelS := by
  simp only [walkCheckTC, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h2'⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hp : E.pad = AB.top := by
    show E.pad = ⟨0, 0⟩
    cases hq : E.pad
    rw [hq] at h2 h2'
    simp only at h2 h2'
    rw [h2, h2']
  exact ⟨placesOK_spec h1, hp, maskOK_spec h3, rfl, rfl, rfl, rfl, h4, h5, cleanFacts_of h6, hpg, hb⟩

variable {sy : Syms} {nm nmS : Names} {d : PipeChangeEnd.Data} {e m0 : Machine}

/-- the configuration of the walk -/
abbrev cfgTC (sy : Syms) (nm : Names) (m0 : Machine) : CfgS :=
  cfgOfTC (spotsT sy m0) (roomGB sy m0) (noHeads (placesR sy nm m0)) (aidsOf sy nm m0) (envR sy nm m0) (refR m0) (knownT sy nm m0) [solidAt sy m0]

/-- **The check on the ROM**, as `RoomMap.mapCheck`, with the places `noHeads (placesR …)` and the paths ended at `solidAt` -/
def mapCheckC (sy : Syms) (nm : Names) (m0 : Machine) : Bool :=
  let P := noHeads (placesR sy nm m0)
  let Q := spotsT sy m0
  let r := refR m0
  let mr := mapRef m0
  walkCheckTC Q (roomGB sy m0) P (aidsOf sy nm m0) (envOf nm sy r) r (knownOf nm ++ bufK P.bufLo P.bufN mr ++ scrK sy m0) [solidAt sy m0] && Q.pg == 0 &&
    decide (Q.bufLo + Q.bufBytes ≤ 2048)

/-- what the check gives -/
structure MapFactsC (sy : Syms) (nm : Names) (m0 : Machine) : Prop where
  ok : RoomOKTC (spotsT sy m0) (roomGB sy m0) (envR sy nm m0) (noHeads (placesR sy nm m0)) (refR m0) (knownT sy nm m0) [solidAt sy m0] (cfgTC sy nm m0)
    fuelS

theorem mapFactsC_of_check (h : mapCheckC sy nm m0 = true) : MapFactsC sy nm m0 := by
  simp only [mapCheckC, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨roomOKTC_of_check h1 h2 h3⟩

/-- **The room's frames, with no head clause and the cut, on the real machines**, as `RoomMap.cond_of_rows`, `clean_of_rows`, `head_of_rows` and
`bump_of_rows`: frame `b` is the first control in the room, a machine with control in the rows of the change; each frame before `a` meets `SiteOK` with no
head offsets and `SolidNo` on each instruction, and starts in the player's routine. Then every frame from `b` to `a` starts in the room's condition with the
map, every instruction of them is `Clean`, and none is at the head's collision routine or at the bump -/
theorem rows_C (hF : MapFactsC sy nmS m0) (hc : RoomMap.startCheckT sy nm d e nmS m0 = true) {seq : Nat → Machine} {inp : Nat → UInt8}
    (next : ∀ n, seq (n + 1) = frame (seq n) (inp n)) {b a : Nat} (hin : PipeChangeEnd.InRowsT sy nm d e (seq b)) (hctl : controllable sy (seq b) = true)
    (sites : ∀ n, b ≤ n → n < a → ∀ j, SiteOK (noHeads (placesR sy nmS m0)) (trace (seq n) (inp n) j))
    (solid : ∀ n, b ≤ n → n < a → ∀ j, SolidNo sy m0 (trace (seq n) (inp n) j))
    (stay : ∀ n, b ≤ n → n < a → (seq n).ram.get! (placesR sy nmS m0).rtI = (refR m0).ram.get! (placesR sy nmS m0).rtI) :
    (∀ n, b ≤ n → n < a → RoomCond (envR sy nmS m0) (refR m0) (knownT sy nmS m0) (seq n)) ∧
    (∀ n, b ≤ n → n < a → ∀ j, PipeWrites.Clean (SideFrame.roomG sy m0) (trace (seq n) (inp n) j)) ∧
    (∀ n, b ≤ n → n < a → ∀ j, (trace (seq n) (inp n) j).pc ≠ PipeWrites.headAt sy m0) ∧
    ∀ n, b ≤ n → n < a → ∀ j, (trace (seq n) (inp n) j).pc ≠ SideFrame.bumpAt sy m0 := by
  have hc' : ∀ n, b ≤ n → n < a → ∀ j, (trace (seq n) (inp n) j).pc ∉ [solidAt sy m0] := fun n h1 h2 j hm =>
    solid n h1 h2 j (List.mem_singleton.1 hm)
  obtain ⟨h1, _, h3, h4⟩ := map_runTC hF.ok next (start_of_rows hc hin hctl) sites hc' stay
  refine ⟨h1, fun n a1 a2 j => clean_of_GB (h3 n a1 a2 j), fun n a1 a2 j he => ?_, fun n a1 a2 j he => ?_⟩
  · apply h4 n a1 a2 j
    rw [he]
    exact List.mem_cons_self
  · apply h4 n a1 a2 j
    rw [he]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end

end Smbrta.HeadUse
