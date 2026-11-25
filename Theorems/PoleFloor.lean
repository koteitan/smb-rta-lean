import Theorems.SurfaceFrames
import Theorems.PoleSlot

/-!
# The touch's frame with a floor after the scroll handler

Up to round 38 the field `PoleJoin.Run.tilesCol` asked, on the touch's frame, right after a read of the side check with his page two or more before the pole's,
at the pole's column, that the area parser's column `c₀` at the frame's start had not come to the pole's column (`PoleSlot.TileSlotC`). This file removes it.

* Where `c₀` has not come to the pole's column, `TileSlotC` is its own conclusion (`PoleJoin.Run.inRange`).
* Where it has, the parser's invariant puts the screen's left edge at the frame's start at least at the floor `16·colP − 384` px, and right after the scroll
  handler's call his pixel is at least that edge (`floor_at`: the edge's bytes kept up to the scroll handler with no cut, `keep_q0`; the clamp,
  `ClampSide.clamp_end`; the scroll moves the edge right, `ScrollRule.scroll_call`; the instruction after the call comes once, `r_once`).
* The walk of the touch's frame with that floor (`walkZL`, the check `floorCheck`): at the instruction after the scroll handler's call the position is met with
  the pieces from the floor on (`floorSplit`); at the push's addition and, on the page two before the pole's, at the side check's addition, his pixel is split
  into its values, and right after the read it is set back to its floor's piece (`coarsen`); right after each read of the side check the page is known to be at
  most one before the pole's, or two before it with the place of the read known and out of the pole's column (`readLow`). So it needs nothing of the reads far
  from the pole (`no_write_frameZL`, `inRange_of_frameZL`).

The other checks: `qCheck0` (the walk of `EdgeStep.qCheck` with the cut list empty) and `rOnceCheck` (the walks of `SubsOnce` with the instruction after the
scroll handler's call). There is no game data in this file. Page: `1-1/f-6-17-23-PoleFloor.md`.
-/

namespace Smbrta.PoleFloor

open PoleFrame
open PoleEntryRule (Spots onCol WriteStep Touches px)
open PipeEntryRule (trace)
open PipeTransitionAll (go)
open PipeWrites (Guard FrameStart okRt fuelG knownOf wTarget opAt)
open FrameKeep (CleanK Watch Watched)
open TaintRun (AS Env Sim AB AM aRows)
open PoleTileWalk (ColMap BufAt HypR okS pairOK)
open PoleTileHeight (HP hpOf ZoneH bandPieces coverN)
open PoleTileFar (TileCol readPF isCutF zoneHF)
open PoleTileKeep (kstepZ zoneTest normZ routeZ startY)
open SideFrame (memB sideNow fillB)

/-! ## The meet of two pieces of a byte -/

/-- the bits that `a` or `b` knows -/
def interB (a b : AB) : AB := ⟨(a.v &&& a.k) ||| (b.v &&& b.k), a.k ||| b.k⟩

/-- the values from `v` on, as a few pieces: `v` itself, and for each bit of `v` that is 0, the bits above it as in `v`, that bit 1, the bits below not known -/
def hiPieces (v : Nat) : List AB :=
  AB.known v.toUInt8 :: (List.range 8).filterMap fun b =>
    if (v / 2 ^ b) % 2 == 0 then
      let hi : UInt8 := (255 - (2 * 2 ^ b - 1) : Nat).toUInt8
      some ⟨(v.toUInt8 &&& hi) ||| (2 ^ b : Nat).toUInt8, hi ||| (2 ^ b : Nat).toUInt8⟩
    else none

/-- every value from `v` on is in a piece -/
def hiCover (v : Nat) : Bool := (List.range 256).all fun n => !decide (v ≤ n) || (hiPieces v).any fun a => memB a n.toUInt8

/-- **The pieces of a position at least `lo` px** (`256·page + pixel`): the page of `lo` with the pixel at least that of `lo`, or a later page -/
def floorPieces (lo : Nat) : List (AB × AB) :=
  (hiPieces (lo % 256)).map (fun a => (AB.known (lo / 256).toUInt8, a)) ++
    (if lo / 256 < 255 then (hiPieces (lo / 256 + 1)).map fun p => (p, AB.top) else [])

/-- the meet of the position's two bytes with a piece, when they agree -/
def meetPos (Q : Spots) (pp xp : AB) (A : AS) : Option AS :=
  if PoleTileRead.meet (A.getK Q.pI) pp && PoleTileRead.meet (A.getK Q.xI) xp then
    some ((A.setK Q.pI (interB (A.getK Q.pI) pp)).setK Q.xI (interB (A.getK Q.xI) xp))
  else none

/-- **The floor's split**: the pieces of the state with the position at least `lo` px -/
def floorSplit (Q : Spots) (lo : Nat) (A : AS) : List AS := (floorPieces lo).filterMap fun p => meetPos Q p.1 p.2 A

/-! ## The walk -/

/-- **The floor**: the floor `lo` in px, the instruction after the scroll handler's call `rPc`, and the push's addition to his pixel `imp` -/
structure Fl where
  lo : Nat
  rPc : UInt16
  imp : UInt16
  deriving Inhabited

/-- the places of the floor, from the symbols and the ROM: the floor is 384 px before the pole's column -/
def flOf (sy : Syms) (m0 : Machine) : Fl :=
  { lo := 16 * PoleSlot.colP (spotsF sy m0) - 384, rPc := sy.PlayerSubs + 3,
    imp := ScreenPage.findOpZ m0 sy.ImpedePlayerMove 0x65 (sy.Player_X_Position &&& 0xFF).toUInt8 64 }

/-- **The pixel back to its floor's piece**: a known pixel from the floor's pixel on is set to the piece of `hiPieces` that holds it (the state knows less) -/
def coarsen (Q : Spots) (L : Fl) (A : AS) : AS :=
  let a := A.getK Q.xI
  if a.isK then
    match (hiPieces (L.lo % 256)).find? (fun p => memB p a.v) with
    | some p => A.setK Q.xI p
    | none => A
  else A

/-- the page is the pole's, or one or two before it -/
def nearP2 (Q : Spots) (A : AS) : Bool := decide (Q.pg ≤ (A.getK Q.pI).maxv.toNat + 2)

/-- the pieces before a step: at the instruction after the scroll handler's call the floor's split, at the push's addition the pixel split into its values,
at the side check's addition of the pixel with the page at most two before the pole's the pixel split into its values, elsewhere those of
`PoleTileFar.zoneTF` -/
def zoneTL (T : Pole) (L : Fl) (A : AS) : List AS :=
  if A.pc == L.rPc then floorSplit T.Q L.lo A
  else if A.pc == L.imp then fillB T.Q.xI A
  else if A.pc == T.Q.adc && sideNow T.Q A && nearP2 T.Q A then fillB T.Q.xI A
  else if A.pc == T.Q.read + 2 && nearP2 T.Q A && !PoleFrame.nearP T.Q A then PoleTileFar.zoneTF T (coarsen T.Q L A)
  else PoleTileFar.zoneTF T A

/-- all the pieces before a step -/
def preL (T : Pole) (H : HP) (L : Fl) (A : AS) : List AS := ((FrameKeep.preK T.K T.G A).flatMap (zoneTL T L)).flatMap (zoneHF T H)

/-- **The test right after a read of the side check**: the page is known to be at most one before the pole's, or it is known to be at most two before it
and the place of the read is known and not in the pole's column -/
def readLow (Q : Spots) (B : AS) : Bool :=
  B.pc != Q.read + 2 || !sideNow Q B || decide (Q.pg ≤ (B.getK Q.pI).minv.toNat + 1) ||
    (decide (Q.pg ≤ (B.getK Q.pI).minv.toNat + 2) && (B.getK Q.ptrI).isK && (B.getK (Q.ptrI + 1)).isK && B.y.isK && !onCol Q (SideFrame.readF Q B))

/-- a state of the table covers the state, by the key of `normZ` -/
def coverZL (C : CfgT) (H : HP) (R : List (UInt16 × UInt16)) (Z : List Nat) (B : AS) : Bool := PoleTileKeep.coverZ C H R Z B

/-- `PoleTileKeep.walkZ` with the pieces `preL` and the test `readLow` -/
def walkZL (C : CfgT) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => (preL C.T H L A).all fun A₁ => okS C.T C.E A₁ && zoneTest C.T H Z C.E A₁ && (kstepZ C.T H Z C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B => okRt C.T.G B && pairOK C.T.Q A₁ B && readPF C.T.Q A₁ B && readLow C.T.Q B &&
      (B.k != A.k || (B.pc != C.T.Q.read + 2 && C.cut.get! B.pc.toNat != 0 && coverZL C H R Z B) || walkZL C H L R Z n B)

/-! ## Finding the table: a search, no part of the proof -/

partial def runZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (ops : Array (AM Unit)) (X0 : PipeWrites.SG) (A0 : AS) :
    PipeWrites.SG := Id.run do
  let G := T.G
  let mut X := X0
  let mut cur := A0
  let mut run := 0
  while true do
    let ps := preL T H L cur
    for A₁ in ps do
      if !zoneTest T H Z E A₁ then
        X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some A₁, failPcs := X.failPcs.insert (A₁.pc.toNat + 196608) (X.failPcs.getD (A₁.pc.toNat + 196608) 0 + 1) }
      for r in kstepZ T H Z E ops A₁ do
        match r with
        | some B =>
          if !readPF T.Q A₁ B || !pairOK T.Q A₁ B || !okS T E A₁ then
            X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some A₁, failPcs := X.failPcs.insert (A₁.pc.toNat + 65536) (X.failPcs.getD (A₁.pc.toNat + 65536) 0 + 1) }
          if !readLow T.Q B then
            X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some A₁, failPcs := X.failPcs.insert (A₁.pc.toNat + 131072) (X.failPcs.getD (A₁.pc.toNat + 131072) 0 + 1) }
        | none => pure ()
    let rs := ps.flatMap (kstepZ T H Z E ops)
    X := { X with steps := X.steps + rs.length, forks := X.forks + (rs.length - 1) }
    let bad := rs.any fun r => match r with
      | none => true
      | some B => !okRt G B
    if bad then
      X := { X with fails := X.fails + 1, firstFail := X.firstFail <|> some cur, failPcs := X.failPcs.insert cur.pc.toNat (X.failPcs.getD cur.pc.toNat 0 + 1) }
    let good := (rs.filterMap id).filter fun b => b.k == cur.k
    match good with
    | [b] =>
      if (X.leaders[b.pc.toNat]?).isNone && run < 64 && !isCutF T b.pc && b.pc != G.je && b.pc != G.subs && b.pc != T.K.entry && b.pc != H.band &&
          b.pc != L.rPc && b.pc != L.imp &&
          (b.pc.toNat == cur.pc.toNat + 1 || b.pc.toNat == cur.pc.toNat + 2 || b.pc.toNat == cur.pc.toNat + 3) then
        cur := b
        run := run + 1
        continue
      else pure ()
    | _ => pure ()
    for b in good do
      X := { X with leaders := X.leaders.insert b.pc.toNat () }
      X := routeZ T H R Z X b
    break
  return X

partial def searchZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (ops : Array (AM Unit)) (cap : Nat) (X0 : PipeWrites.SG) :
    PipeWrites.SG := Id.run do
  let mut X := X0
  while true do
    if cap ≤ X.steps then break
    match X.pending.minEntry? with
    | none => break
    | some (key, A) =>
      X := { X with pending := X.pending.erase key }
      X := runZL T H L R Z E ops X A
  return X

def searchOfZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (W : List Watch) (cap : Nat) : PipeWrites.SG :=
  let ops := (aRows E).toArray
  searchZL T H L R Z E ops cap ([startY T W false, startY T W true].foldl (routeZ T H R Z) {})

/-- the table of the search -/
def cfgOfZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (W : List Watch) : CfgT :=
  let q := PipeWrites.tableOfS (searchOfZL T H L R Z E W 1000000000)
  { E, ops := (aRows E).toArray, T, t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2 }

/-- **The check**: as `PoleTileKeep.frameCheckZ`, with this walk; and the floor's pieces cover every position from the floor on -/
def frameCheckZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (W : List Watch) : Bool :=
  let C := cfgOfZL T H L R Z E W
  PoleTileWalk.frameBase T && coverN (bandPieces H.R) 256 && coverN (PoleTileRead.yPieces H.R) (PoleTileRead.hiR H.R) && decide (H.R.yI < 2048) &&
    hiCover (L.lo % 256) && (!decide (L.lo / 256 < 255) || hiCover (L.lo / 256 + 1)) && decide (L.lo < 65536) && decide (T.Q.pI ≠ T.Q.xI) &&
    decide (T.Q.saveI ≠ T.Q.xI) &&
    C.t.all (walkZL C H L R Z fuelG) && walkZL C H L R Z fuelG (startY T W false) && walkZL C H L R Z fuelG (startY T W true) && PoleTileWalk.readOK T E

/-- what the search finds: no part of the proof -/
def searchReportZL (sy : Syms) (m0 : Machine) (cap : Nat) : String :=
  let T := PoleTileKeep.poleY sy m0
  let H := hpOf sy m0
  let L := flOf sy m0
  let E := PipeEntryRule.envOf m0
  let X := searchOfZL T H L (PoleTileKeep.rangesZ sy) (PoleTileKeep.zoneB sy m0) E (PoleTileKeep.watchB sy m0) cap
  let fp := (X.failPcs.toList.mergeSort (fun a b => a.2 ≥ b.2)).take 24
  s!"floor walk: floor {L.lo} px, after the call {L.rPc.toNat}, push {L.imp.toNat}; {X.steps} steps, {X.forks} forks, {X.fails} failures {fp}, table {X.multi.size}, states {X.done.size}"

/-- **The check on the ROM** of the floor walk -/
def floorCheck (sy : Syms) (m0 : Machine) : Bool :=
  frameCheckZL (PoleTileKeep.poleY sy m0) (hpOf sy m0) (flOf sy m0) (PoleTileKeep.rangesZ sy) (PoleTileKeep.zoneB sy m0) (PipeEntryRule.envOf m0)
    (PoleTileKeep.watchB sy m0)

/-! ## The edge up to the scroll handler, with no cut -/

open AfterKeep (tableBut rkOn guardH)

/-- `EdgeStep.qbCfg` with no cut at the stores of the routine, the mode or the task -/
def qbCfg0 (sy : Syms) (m0 : Machine) (v : UInt8) (b : Nat) (cuts : List AS) : FrameKeep.CfgK :=
  let S := FrameKeep.spotOf sy m0
  let G := guardH sy m0 b
  let E := { PipeEntryRule.envOf m0 with rkI := b }
  let W := CtrlKeep.watchA sy m0 v
  let key := PrevKeep.keyP S G W
  let P := PrevKeep.searchFrom sy m0 E (b :: CtrlKeep.spareI sy m0) [] W [] (fun A => A.pc == sy.PlayerSubs)
    (cuts.map fun B => rkOn (CtrlKeep.toA W (CtrlKeep.valA sy v) B))
  let q := tableBut key sy.PlayerSubs P.X
  { E, ops := (aRows E).toArray, S, G, W, t := q.1, kl := q.1.map PipeWrites.knownOf, idx := q.2.1, cut := q.2.2, key, fin := fun _ => true }

/-- `EdgeStep.cfgQb` with no cut -/
def cfgQb0 (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (b : Nat) (C1 : FrameKeep.CfgK) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgOf sy m0 q b true with
    after := fun B => EdgeStep.walkQR C1 [] sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK (rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B)) }

/-- **The check of the edge up to the scroll handler with no cut** (`EdgeStep.qCheck` with the cut list empty) -/
def qCheck0 (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  sy.PlayerCtrlRoutine != sy.PlayerSubs && sy.PlayerSubs != sy.EndlessLoop &&
  (EdgeStep.eI sy m0).all fun b =>
    let C1 := qbCfg0 sy m0 v b cuts
    CtrlKeep.ctrlCheck1 (cfgQb0 sy m0 v q b C1) && C1.t.all (EdgeStep.walkQR C1 [] sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK)

/-- the sizes of the tables of `qCheck0`: no part of the proof -/
def qReport0 (sy : Syms) (m0 : Machine) (v : UInt8) : String :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let parts := (EdgeStep.eI sy m0).map fun b =>
    let C1 := qbCfg0 sy m0 v b cuts
    s!"byte {b}: table {C1.t.size}, cut walk {CtrlKeep.ctrlCheck1 (cfgQb0 sy m0 v q b C1)}, table walk {C1.t.all (EdgeStep.walkQR C1 [] sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK)}"
  s!"qCheck0: {parts}"

/-! ## The instruction after the scroll handler's call, at most once -/

/-- the instruction after the scroll handler's call -/
abbrev rPc (sy : Syms) : UInt16 := sy.PlayerSubs + 3

/-- the search from the frame's start to the instruction after the call: no part of the proof -/
def r1Search (sy : Syms) (m0 : Machine) : PrevKeep.PS :=
  let G := FrameKeep.guardK sy m0
  PrevKeep.searchFrom sy m0 (PipeEntryRule.envOf m0) [] [] [] [] (fun A => A.pc == rPc sy) [FrameKeep.startK G [] false, FrameKeep.startK G [] true]

/-- the first walk's table -/
def cfgR1 (sy : Syms) (m0 : Machine) (P : PrevKeep.PS) : FrameKeep.CfgK :=
  SubsOnce.cfgOfX sy m0 (AfterKeep.tableBut (PrevKeep.keyP (FrameKeep.spotOf sy m0) (FrameKeep.guardK sy m0) []) (rPc sy) P.X)

/-- the second walk's table, from the states at the instruction after the call `starts` -/
def cfgR2 (sy : Syms) (m0 : Machine) (starts : List AS) : FrameKeep.CfgK :=
  let P := PrevKeep.searchFrom sy m0 (PipeEntryRule.envOf m0) [] [] [] [] (fun A => A.pc == rPc sy) starts
  SubsOnce.cfgOfX sy m0 (FrameKeep.tableOfKW (PrevKeep.keyP (FrameKeep.spotOf sy m0) (FrameKeep.guardK sy m0) []) P.X)

/-- **The check**: `SubsOnce.subsCheck` with the instruction after the call in place of the scroll handler -/
def rOnceCheck (sy : Syms) (m0 : Machine) : Bool :=
  let G := FrameKeep.guardK sy m0
  let P := r1Search sy m0
  let C1 := cfgR1 sy m0 P
  let C2 := cfgR2 sy m0 P.stops.toList
  let Q := rPc sy
  Q != G.idle && decide (G.late < dotsPerFrame) &&
    C1.t.all (SubsOnce.walkS1 C1 Q (SubsOnce.atS C2 Q) FrameKeep.fuelK) && SubsOnce.walkS1 C1 Q (SubsOnce.atS C2 Q) FrameKeep.fuelK (FrameKeep.startK G [] false) &&
    SubsOnce.walkS1 C1 Q (SubsOnce.atS C2 Q) FrameKeep.fuelK (FrameKeep.startK G [] true) && C2.t.all (SubsOnce.walkS2 C2 Q FrameKeep.fuelK)

/-! ## Proofs: the edge up to the scroll handler, the instruction after the call at most once -/

section Frames
open PipeTransition (frame)
open FrameModel (Good Rom)
variable {sy : Syms} {m0 : Machine}

theorem storesTo_nil (prg : ByteArray) (mask pc : UInt16) : FrameKeep.storesTo [] prg mask pc = false := by
  simp [FrameKeep.storesTo]

/-- **A frame in control keeps the edge's bytes from its start to the scroll handler**, as `EdgeStep.keep_q`, but with no condition on the stores of the routine, the
mode or the task (the walk of `qCheck0` does not cut them): so it holds on the touch's frame too. -/
theorem keep_q0 (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hq : qCheck0 sy m0 v = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hH : ∀ x ∈ EdgeStep.eI sy m0, ∀ j, FrameKeep.CleanK (guardH sy m0 x) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    ∀ x ∈ EdgeStep.eI sy m0, Good (Rom.of m0) (trace m i k) ∧ (trace m i k).frame = m.frame ∧ (trace m i k).ram.get! x = m.ram.get! x := by
  simp only [qCheck0, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hq
  obtain ⟨⟨hne1, _⟩, hbq⟩ := hq
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hx' : ∀ j, FrameKeep.storesTo [] (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := fun j => storesTo_nil _ _ _
  intro x hxI
  obtain ⟨h1, ht⟩ := hbq x hxI
  generalize CtrlKeep.cutTable sy m0 true = q at h1 ht
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at h1 ht
  rcases CtrlKeep.cut_or_end2 (C := cfgQb0 sy m0 v q x (qbCfg0 sy m0 v x cuts)) h1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with
    ⟨k₀, a1, a2, _, a4, a5, B, hB1, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    simp only [CtrlKeep.atCut, Bool.and_eq_true, Bool.not_eq_true'] at hB1
    have hcut := hs.rkv hB1.1.1.1.1.1.1
    rw [if_neg (by simp [hB1.1.1.1.1.1.2])] at hcut
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hsR := AfterKeep.sim_rkOn (b := x) hsA
    have hw : EdgeStep.walkQR (qbCfg0 sy m0 v x cuts) [] sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK
        (rkOn (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B)) = true := hB2
    obtain ⟨k₁, hk1, hq1, hfr1, _, hbt, B₁, hat, hs₁⟩ := EdgeStep.qR_run (C := qbCfg0 sy m0 v x cuts) ht rfl rfl hw hsR a2 a5 (hH x hxI) hx'
    have hkk : k = k₁ := by
      rcases Nat.lt_trichotomy k k₁ with h | h | h
      · exfalso
        by_cases e : k = k₀
        · subst e
          rw [a1] at hpc
          exact hne1 hpc
        · exact hbt k (by omega) h hpc
      · exact h
      · exact absurd hq1 (hb k₁ hk1 h)
    subst hkk
    simp only [EdgeStep.atRk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hat
    obtain ⟨⟨⟨hrk, hsp⟩, hnmi⟩, hctl⟩ := hat
    refine ⟨⟨hs₁.prg, hs₁.mask, by rw [hs₁.nmi]; exact hnmi, hs₁.halted, hs₁.trk, hs₁.size, CtrlKeep.nmi_off_of (by rw [hctl]; rfl) hs₁.ppuCtrl⟩, hfr1, ?_⟩
    have e := hs₁.rkv hrk
    rw [if_neg (by simp [hsp])] at e
    exact e.trans hcut
  · exact absurd harr (hno n₀ hf0)

/-- **A frame in control comes to the instruction after the scroll handler's call at most once** (`SubsOnce.subs_once` with that instruction in place of the scroll
handler): two instructions of it there are the same. -/
theorem r_once (hc : rOnceCheck sy m0 = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) :
    ∀ k k', (trace m i k).pc = rPc sy → (trace m i k').pc = rPc sy → k = k' := by
  simp only [rOnceCheck, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨hQ, _⟩, ht1⟩, hs0⟩, hs1⟩, ht2⟩ := hc
  generalize r1Search sy m0 = P at ht1 hs0 hs1 ht2
  obtain ⟨b, hs⟩ := FrameKeep.sim_startK (E := PipeEntryRule.envOf m0) (W := []) rfl h0 (fun w hw => absurd hw (List.not_mem_nil))
  have hs' : Sim (PipeEntryRule.envOf m0) (m.frame, 2) (FrameKeep.startK (FrameKeep.guardK sy m0) [] b) (trace m i 0) :=
    { hs with pad := TaintRun.mem_top _ }
  have hw0 : SubsOnce.walkS1 (cfgR1 sy m0 P) (rPc sy) (SubsOnce.atS (cfgR2 sy m0 P.stops.toList) (rPc sy)) FrameKeep.fuelK
      (FrameKeep.startK (FrameKeep.guardK sy m0) [] b) = true := by
    cases b with
    | false => exact hs0
    | true => exact hs1
  have hp0 : (trace m i 0).pc ≠ rPc sy := by
    show m.pc ≠ rPc sy
    rw [h0.pc]
    exact fun h => hQ h.symm
  have hT : 2 ≤ (m.frame, (2 : UInt8)).2.toNat := by show 2 ≤ (2 : UInt8).toNat; decide
  rcases SubsOnce.run_S1 (C := cfgR1 sy m0 P) (F := (m.frame, 2)) ht1 rfl rfl hT hQ (k := 0) hw0 hs' rfl (by show m.fdot + 3 * 0 ≤ m.fdot; omega) hcl with
    ⟨k₁, h1, h2, h3, h4, h5, B, hB, hsB⟩ | hno
  · have hno2 := SubsOnce.run_S2 (C := cfgR2 sy m0 P.stops.toList) (F := (m.frame, 2)) ht2 rfl rfl hT hQ hB hsB h4 h5 hcl
    have one : ∀ k, (trace m i k).pc = rPc sy → k = k₁ := by
      intro k hk
      rcases Nat.lt_trichotomy k k₁ with h | h | h
      · by_cases hk0 : k = 0
        · subst hk0
          exact absurd hk hp0
        · exact absurd hk (h3 k (by omega) h)
      · exact h
      · exact absurd hk (hno2 k h)
    intro k k' hk hk'
    rw [one k hk, one k' hk']
  · intro k _ hk _
    by_cases hk0 : k = 0
    · subst hk0
      exact absurd hk hp0
    · exact absurd hk (hno k (by omega))

/-- **His pixel right after the scroll handler's call on a frame in control is at least the screen's left edge of the frame's start**, on any frame in control
that comes to the player's routine and to the scroll handler, the touch's frame too. The frame keeps the edge's bytes up to the scroll handler (`keep_q0`, with no
condition on the stores of the routine, the mode or the task); the scroll's part keeps the right edge's relation (`RightEdge.scroll_rel`); the routine of the
offscreen bits and the clamp leave him at most 255 px right of the left edge there (`ClampSide.clamp_end`, `ClampSide.left_of`); the return keeps the RAM
(`SurfaceFrames.ret_step`). The whole call moves the left edge right by `Y ≤ X` or keeps it (`ScrollRule.scroll_call`); both ways come to the instruction after the
call, which the frame comes to once (`r_once`). `hlow` puts the edge below the last page, so no sum wraps. -/
theorem floor_at (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} (hq : qCheck0 sy m0 v = true) (hro : rOnceCheck sy m0 = true)
    (hsub : SubsOnce.subsCheck sy m0 = true) (hrc : RightEdge.check sy m0 = true) (hcs : ClampSide.checkAll sy m0 = true)
    (hscc : ScreenClamp.check sy m0 = true) (hsr : ScrollRule.check sy m0 = true) (hidle : FrameModel.idleAt (FrameModel.Rom.of m0) sy.EndlessLoop = true)
    {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hclE : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat} (harr : SurfaceFrames.Arrive sy m i n₀)
    {kq : Nat} (hkq : n₀ ≤ kq) (hpq : (trace m i kq).pc = sy.PlayerSubs)
    (hrel : RightEdge.Rel (ClampSide.places sy m0) m) (hlow : ScrollRule.left16 (ScrollRule.places sy m0) m + 384 < 65280) :
    ∀ j, (trace m i j).pc = rPc sy → ScrollRule.left16 (ScrollRule.places sy m0) m ≤ EdgeStep.pixel16 sy (trace m i j) := by
  intro j hj
  have hsub1 : ∀ j', n₀ < j' → j' < kq → (trace m i j').pc ≠ sy.PlayerSubs := fun j' _ h2 hp =>
    absurd (SubsOnce.subs_once hsub h0 hclK j' kq hp hpq) (by omega)
  have hK := keep_q0 hc hq h0 (fun n => FrameKeep.cleanK_of_E (hclE n)) (fun x hx n => EdgeStep.cleanH_of_E hx (hclE n)) hv harr.1 harr.2.1 harr.2.2 hkq hpq hsub1
  have hx0 : ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat ∈ EdgeStep.eI sy m0 := List.mem_cons_self
  have hp0 : ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat ∈ EdgeStep.eI sy m0 := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hgQ, hfQ, _⟩ := hK _ hx0
  have hE : ∀ x ∈ EdgeStep.eI sy m0, (trace m i kq).ram.get! x = m.ram.get! x := fun x hx => (hK x hx).2.2
  have rQ : RightEdge.Rel (ClampSide.places sy m0) (trace m i kq) := SurfaceFrames.rel_congr hE hrel
  have eQ : ScrollRule.left16 (ScrollRule.places sy m0) (trace m i kq) = ScrollRule.left16 (ScrollRule.places sy m0) m := by
    show ((trace m i kq).ram.get! ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat).toNat * 256 +
        ((trace m i kq).ram.get! ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat).toNat =
      (m.ram.get! ((ScreenClamp.places sy m0).edgeP &&& 0x7FF).toNat).toNat * 256 + (m.ram.get! ((ScreenClamp.places sy m0).edgeX &&& 0x7FF).toNat).toNat
    rw [hE _ hx0, hE _ hp0]
  have ht : ∀ n, (trace m i n).pc ≠ sy.EndlessLoop → (trace m i n).fdot ≤ dotsPerFrame - 64 := fun n hn => (hclK n).time hn
  -- the scroll's part with the right edge's relation, the routine of the offscreen bits and the clamp, the return
  obtain ⟨k2, g2, pc2, s2, hi2, lo2, _, _, C2, rel2⟩ := RightEdge.scroll_rel hrc hgQ hpq
  have hR1 := rel2 rQ
  obtain ⟨k3, g3, pc3, s3, we3, _, up3, hp3, _, C3⟩ := ClampSide.clamp_end hcs hscc g2 pc2
  have hl3 := ClampSide.left_of hcs hR1 hp3
  have C23 : FrameModel.InFrameN (FrameModel.Rom.of m0) (trace m i kq) (k2 + k3) := FrameModel.InFrameN.add' C2 rfl C3
  generalize hQ2 : FrameModel.stepN k2 (trace m i kq) = Q2 at g2 pc2 s2 hi2 lo2 hR1 we3 up3 hp3 hl3 C3 g3 pc3 s3
  generalize hQ3 : FrameModel.stepN k3 Q2 = Q3 at we3 up3 hp3 hl3 g3 pc3 s3
  have lo3 : Q3.ram.get! (FrameModel.stkI (Q3.s + 1)) = (sy.PlayerSubs + 2).toUInt8 := by
    rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add1]
    exact lo2
  have hi3 : Q3.ram.get! (FrameModel.stkI (Q3.s + 1 + 1)) = ((sy.PlayerSubs + 2) >>> 8).toUInt8 := by
    rw [s3, up3 _ (by simp), s2, ScrollRule.sub2_add2]
    exact hi2
  obtain ⟨_, pc4, rm4, C4⟩ := SurfaceFrames.ret_step hscc g3 pc3 lo3 hi3
  have C234 : FrameModel.InFrameN (FrameModel.Rom.of m0) (trace m i kq) (k2 + k3 + 1) := by
    refine FrameModel.InFrameN.add' C23 ?_ C4
    rw [FrameModel.stepN_add, hQ2, hQ3]
  have tr4 := FrameModel.trace_inFrame hidle hfQ C234 ht (k2 + k3 + 1) (Nat.le_refl _)
  rw [FrameModel.stepN_add, FrameModel.stepN_add, hQ2, hQ3] at tr4
  -- the whole call, for the edge
  obtain ⟨k', _, pc', _, hl', C'⟩ := ScrollRule.scroll_call hsr hgQ hpq
  have tr' := FrameModel.trace_inFrame hidle hfQ C' ht k' (Nat.le_refl _)
  have e1 := r_once hro h0 hclK j (kq + (k2 + k3 + 1)) hj (by rw [tr4.1]; exact pc4)
  have e2 := r_once hro h0 hclK (kq + k') (kq + (k2 + k3 + 1)) (by rw [tr'.1]; exact pc') (by rw [tr4.1]; exact pc4)
  have eS : FrameModel.stepN k' (trace m i kq) = FrameModel.stepN 1 Q3 := by rw [← tr'.1, ← tr4.1, e2]
  have eJ : trace m i j = FrameModel.stepN 1 Q3 := by rw [e1, tr4.1]
  have eP : EdgeStep.pixel16 sy (trace m i j) = ClampSide.pix16 (ClampSide.places sy m0) Q3 := by
    rw [eJ]
    show ClampSide.pix16 (ClampSide.places sy m0) (FrameModel.stepN 1 Q3) = _
    unfold ClampSide.pix16
    rw [rm4]
  have eL : ∀ X : Machine, ScrollRule.left16 (ScrollRule.places sy m0) X = ClampSide.edge16 (ClampSide.places sy m0) 0 X := by
    intro X
    unfold ScrollRule.left16 ClampSide.edge16
    rw [ClampSide.eX_zero, ClampSide.eP_zero]
    rfl
  have eR : ScrollRule.left16 (ScrollRule.places sy m0) (FrameModel.stepN k' (trace m i kq)) = ClampSide.edge16 (ClampSide.places sy m0) 0 Q2 := by
    rw [eS, eL]
    unfold ClampSide.edge16
    rw [rm4, we3 _ (by simp [ClampSide.EW]), we3 _ (by simp [ClampSide.EW])]
  rw [eP]
  rw [eR, eQ] at hl'
  have hp16 := ClampSide.pix16_lt (ClampSide.places sy m0) Q3
  rcases hl' with h | ⟨_, Y, hY, h⟩
  · rw [h] at hl3
    omega
  · have hY2 := (ScrollRule.amountOf (ScrollRule.places sy m0) (trace m i kq)).toNat_lt
    rw [h] at hl3
    have hm : (ScrollRule.left16 (ScrollRule.places sy m0) m + Y.toNat) % 65536 = ScrollRule.left16 (ScrollRule.places sy m0) m + Y.toNat :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm] at hl3
    omega

end Frames

/-! ## Proofs: the floor walk covers every machine -/

section Walk
variable {E : Env} {F : Nat × UInt8}
open PoleTileRead (TR)

theorem mem_interB {a b : AB} {x : UInt8} (ha : a.mem x) (hb : b.mem x) : (interB a b).mem x := by
  refine TaintRun.mem_iff.2 fun i hi => ?_
  have a1 := TaintRun.mem_iff.1 ha i hi
  have a2 := TaintRun.mem_iff.1 hb i hi
  simp only [interB, TaintRun.bt_and, TaintRun.bt_or]
  revert a1 a2
  generalize TaintRun.bt x i = p, TaintRun.bt a.v i = r, TaintRun.bt a.k i = s, TaintRun.bt b.v i = t, TaintRun.bt b.k i = u
  revert p r s t u
  decide

theorem meet_of_mem {a b : AB} {x : UInt8} (ha : a.mem x) (hb : b.mem x) : PoleTileRead.meet a b = true := by
  have e : (a.v ^^^ b.v) &&& a.k &&& b.k = 0 := by
    apply TaintRun.bt_ext
    intro i hi
    have a1 := TaintRun.mem_iff.1 ha i hi
    have a2 := TaintRun.mem_iff.1 hb i hi
    rw [TaintRun.bt_zero hi]
    simp only [TaintRun.bt_and, TaintRun.bt_xor]
    revert a1 a2
    generalize TaintRun.bt x i = p, TaintRun.bt a.v i = r, TaintRun.bt a.k i = s, TaintRun.bt b.v i = t, TaintRun.bt b.k i = u
    revert p r s t u
    decide
  unfold PoleTileRead.meet
  rw [e]
  rfl

/-- a value from `v` on is in a piece of `hiPieces v` -/
theorem hi_piece {v : Nat} (h : hiCover v = true) {x : UInt8} (hx : v ≤ x.toNat) : ∃ a ∈ hiPieces v, a.mem x := by
  have := List.all_eq_true.1 h x.toNat (List.mem_range.2 x.toNat_lt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.any_eq_true] at this
  rcases this with h1 | ⟨a, ha, hm⟩
  · exact absurd hx h1
  · refine ⟨a, ha, ?_⟩
    have e : x.toNat.toUInt8 = x := by simp
    rw [e] at hm
    exact SideFrame.memB_iff.1 hm

/-- **What the check says of the floor's pieces** -/
structure FloorOK (Q : Spots) (L : Fl) : Prop where
  c1 : hiCover (L.lo % 256) = true
  c2 : L.lo / 256 < 255 → hiCover (L.lo / 256 + 1) = true
  lt : L.lo < 65536
  ne : Q.pI ≠ Q.xI
  ns : Q.saveI ≠ Q.xI

/-- **The floor's split covers every machine with the position at least the floor** -/
theorem cov_floor {Q : Spots} {L : Fl} (hF : FloorOK Q L) (hb : PreT Q) {A : AS} {m : Machine} (hs : Sim E F A m) (hlo : L.lo ≤ px Q m) :
    ∃ B ∈ floorSplit Q L.lo A, Sim E F B m ∧ B.k = A.k := by
  unfold px at hlo
  have hp := (m.ram.get! Q.pI).toNat_lt
  have hx := (m.ram.get! Q.xI).toNat_lt
  have hmp := hs.ram Q.pI hb.pI
  have hmx := hs.ram Q.xI hb.xI
  have hlt := hF.lt
  have key : ∃ p ∈ floorPieces L.lo, p.1.mem (m.ram.get! Q.pI) ∧ p.2.mem (m.ram.get! Q.xI) := by
    by_cases h1 : (m.ram.get! Q.pI).toNat = L.lo / 256
    · have hx2 : L.lo % 256 ≤ (m.ram.get! Q.xI).toNat := by omega
      obtain ⟨a, ha, hm⟩ := hi_piece hF.c1 hx2
      refine ⟨(AB.known (L.lo / 256).toUInt8, a), List.mem_append_left _ (List.mem_map.2 ⟨a, ha, rfl⟩), ?_, hm⟩
      show (AB.known (L.lo / 256).toUInt8).mem (m.ram.get! Q.pI)
      rw [toUInt8_eq h1]
      exact TaintRun.mem_known_self _
    · have h2 : L.lo / 256 + 1 ≤ (m.ram.get! Q.pI).toNat := by omega
      have h3 : L.lo / 256 < 255 := by omega
      obtain ⟨a, ha, hm⟩ := hi_piece (hF.c2 h3) h2
      refine ⟨(a, AB.top), List.mem_append_right _ ?_, hm, TaintRun.mem_top _⟩
      rw [if_pos h3]
      exact List.mem_map.2 ⟨a, ha, rfl⟩
  obtain ⟨⟨pp, xp⟩, hpm, h1, h2⟩ := key
  have e : meetPos Q pp xp A = some ((A.setK Q.pI (interB (A.getK Q.pI) pp)).setK Q.xI (interB (A.getK Q.xI) xp)) := by
    unfold meetPos
    rw [meet_of_mem hmp h1, meet_of_mem hmx h2]
    rfl
  exact ⟨_, List.mem_filterMap.2 ⟨(pp, xp), hpm, e⟩,
    PipeEntryRule.sim_setK' (PipeEntryRule.sim_setK' hs (mem_interB hmp h1)) (mem_interB hmx h2), rfl⟩

/-- the floor at one instruction: right after the scroll handler's call, his position is at least the floor -/
def FloorAt (Q : Spots) (L : Fl) (m : Machine) : Prop := m.pc = L.rPc → L.lo ≤ px Q m

theorem getK_setK_ne' {A : AS} {i j : Nat} {b : AB} (h : i ≠ j) : (A.setK i b).getK j = A.getK j := by
  unfold AS.setK AS.getK
  simp [ByteArray.get!, ByteArray.set!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne h]

theorem coarsen_pc (Q : Spots) (L : Fl) (A : AS) : (coarsen Q L A).pc = A.pc := by
  unfold coarsen
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem coarsen_k (Q : Spots) (L : Fl) (A : AS) : (coarsen Q L A).k = A.k := by
  unfold coarsen
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem coarsen_getK {Q : Spots} {L : Fl} {A : AS} {i : Nat} (h : Q.xI ≠ i) : (coarsen Q L A).getK i = A.getK i := by
  unfold coarsen
  dsimp only
  split
  · split
    · exact getK_setK_ne' h
    · rfl
  · rfl

theorem sim_coarsen {Q : Spots} {L : Fl} (hb : PreT Q) {A : AS} {m : Machine} (hs : Sim E F A m) : Sim E F (coarsen Q L A) m := by
  unfold coarsen
  dsimp only
  split
  · rename_i hk
    split
    · rename_i p hp
      have hm := hs.ram Q.xI hb.xI
      have e : m.ram.get! Q.xI = (A.getK Q.xI).v := PipeEntryRule.known_eq hk hm
      have hpm := List.find?_some hp
      exact PipeEntryRule.sim_setK' hs (by rw [e]; exact SideFrame.memB_iff.1 hpm)
    · exact hs
  · exact hs

/-- `PoleTileFar.cov_zoneTF` with the floor's split and the split of the pixel at the push -/
theorem cov_zoneTL {T : Pole} {L : Fl} {A : AS} {m : Machine} (hb : ZoneOK T) (hF : FloorOK T.Q L) (hh : HypR T m) (hfl : FloorAt T.Q L m) (hT : TR T.Q A m)
    (hs : Sim E F A m) : ∃ B ∈ zoneTL T L A, Sim E F B m ∧ B.k = A.k := by
  unfold zoneTL
  by_cases h1 : (A.pc == L.rPc) = true
  · rw [if_pos h1]
    exact cov_floor hF hb.pre hs (hfl (by rw [hs.pc]; exact beq_iff_eq.1 h1))
  rw [if_neg h1]
  by_cases h2 : (A.pc == L.imp) = true
  · rw [if_pos h2]
    exact SideFrame.cov_fill hb.pre.xI A m hs
  rw [if_neg h2]
  by_cases h3 : (A.pc == T.Q.adc && sideNow T.Q A && nearP2 T.Q A) = true
  · rw [if_pos h3]
    exact SideFrame.cov_fill hb.pre.xI A m hs
  rw [if_neg h3]
  by_cases h4 : (A.pc == T.Q.read + 2 && nearP2 T.Q A && !PoleFrame.nearP T.Q A) = true
  · rw [if_pos h4]
    have hs' := sim_coarsen (L := L) hb.pre hs
    have hT' : TR T.Q (coarsen T.Q L A) m := fun hp hn => hT (by rw [coarsen_pc] at hp; exact hp)
      (by unfold sideNow at hn ⊢; rw [coarsen_getK (Ne.symm hF.ns)] at hn; exact hn)
    obtain ⟨B, hB, h5, h6⟩ := PoleTileFar.cov_zoneTF hb hh hT' hs'
    exact ⟨B, hB, h5, h6.trans (coarsen_k _ _ _)⟩
  rw [if_neg h4]
  exact PoleTileFar.cov_zoneTF hb hh hT hs

/-- every machine that meets the conditions is in a piece -/
theorem cov_preL {T : Pole} {H : HP} {L : Fl} {A : AS} {m : Machine} (hb : ZoneOK T) (hF : FloorOK T.Q L) (hz : ZoneH H) (hc : CleanK T.G T.K.store m)
    (hh : HypR T m) (hfl : FloorAt T.Q L m) (hT : TR T.Q A m) (hs : Sim E F A m) : ∃ B ∈ preL T H L A, Sim E F B m ∧ B.k = A.k := by
  obtain ⟨B, hB, h1, h2⟩ := FrameKeep.cov_preK hc hs
  obtain ⟨er, ek, ep⟩ := PoleTileRead.preK_same hB
  have hTB : TR T.Q B m := fun hp hn => hT (ep ▸ hp) (by rw [← PoleTileRead.sideNow_eq er ek]; exact hn)
  obtain ⟨D, hD, h3, h4⟩ := cov_zoneTL hb hF hh hfl hTB h1
  obtain ⟨D', hD', h5, h6⟩ := PoleTileFar.cov_zoneHF (T := T) hz h3
  exact ⟨D', List.mem_flatMap.2 ⟨D, List.mem_flatMap.2 ⟨B, hB, hD⟩, hD'⟩, h5, h6.trans (h4.trans h2)⟩

/-! ## Proofs: the floor walk on a real frame -/

/-- what the floor walk's check says -/
structure FrameOKZL (T : Pole) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (E : Env) (W : List Watch) : Prop where
  rt : T.G.rtI < 2048
  zone : ZoneOK T
  zh : ZoneH H
  fl : FloorOK T.Q L
  table : (cfgOfZL T H L R Z E W).t.all (walkZL (cfgOfZL T H L R Z E W) H L R Z fuelG) = true
  s0 : walkZL (cfgOfZL T H L R Z E W) H L R Z fuelG (startY T W false) = true
  s1 : walkZL (cfgOfZL T H L R Z E W) H L R Z fuelG (startY T W true) = true
  read : PoleTileWalk.ReadFacts T E

theorem frameOKZL_of_check {T : Pole} {H : HP} {L : Fl} {R : List (UInt16 × UInt16)} {Z : List Nat} {E : Env} {W : List Watch} (hp : T.Q.ptrI + 1 < 2048)
    (h : frameCheckZL T H L R Z E W = true) : FrameOKZL T H L R Z E W := by
  simp only [frameCheckZL, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, hY1⟩, hY2⟩, hyI⟩, hc1⟩, hc2⟩, hlt⟩, hne⟩, hns⟩, ht⟩, h0⟩, h1⟩, hr⟩ := h
  simp only [PoleTileWalk.frameBase, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩, b10⟩, b11⟩, _⟩, _⟩, _⟩ := hB
  exact ⟨b1, ⟨⟨b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩, hp⟩, ⟨hY1, hY2, hyI⟩, ⟨hc1, fun h3 => hc2.resolve_left (by omega), hlt, hne, hns⟩, ht, h0, h1,
    PoleTileWalk.readFacts_of hr⟩

section
variable {C : CfgT} {H : HP} {L : Fl} {R : List (UInt16 × UInt16)} {Z : List Nat} {Fu : Nat} {F : Nat × UInt8}

def LiveZL (C : CfgT) (H : HP) (L : Fl) (R : List (UInt16 × UInt16)) (Z : List Nat) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ A.k = 0 ∧ ∃ n, walkZL C H L R Z n A = true

theorem cover_liveZL (ht : C.t.all (walkZL C H L R Z Fu) = true) (hkl : C.kl = C.t.map knownOf) {B : AS} {m : Machine} (hs : Sim C.E F B m) (hk : B.k = 0)
    (h : coverZL C H R Z B = true) : ∃ D, LiveZL C H L R Z F D m := by
  unfold coverZL PoleTileKeep.coverZ at h
  split at h
  · rename_i i _
    split at h
    · rename_i D l e1 e2
      obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e1
      have hl : l = knownOf D := by
        rw [hkl] at e2
        rw [Array.getElem?_map, e1] at e2
        exact (Option.some.inj e2).symm
      rw [hl] at h
      have hle := PipeWrites.leK_le h
      have hall := (Array.all_eq_true.1 ht) i hi
      rw [he] at hall
      have hDk : D.k = 0 := by
        have e3 := PipeWrites.le_k hle
        omega
      exact ⟨D, TaintRun.sim_le hle hs, hDk, Fu, hall⟩
    · cases h
  · cases h

/-- one step of the machine from a live state of the floor walk -/
theorem live_stepZL (ht : C.t.all (walkZL C H L R Z Fu) = true) (hkl : C.kl = C.t.map knownOf) (hops : C.ops = (aRows C.E).toArray) (hT : 2 ≤ F.2.toNat)
    (hb : ZoneOK C.T) (hF : FloorOK C.T.Q L) (hz : ZoneH H) (hr : C.T.G.rtI < 2048) {A : AS} {m : Machine} (hl : LiveZL C H L R Z F A m)
    (hc : CleanK C.T.G C.T.K.store m) (hp : PosAt C.T.Q C.T.ps m) (hh : HypR C.T m) (hfl : FloorAt C.T.Q L m) (hTR : PoleTileRead.TR C.T.Q A m) :
    ∃ A₁ B, Sim C.E F A₁ m ∧ okS C.T C.E A₁ = true ∧ Sim C.E F B (go step m).2 ∧ pairOK C.T.Q A₁ B = true ∧ readPF C.T.Q A₁ B = true ∧
      readLow C.T.Q B = true ∧ (go step m).2.ram.get! C.T.G.rtI ≠ C.T.G.ev ∧
      (F.1 < (go step m).2.frame ∨ ∃ A', LiveZL C H L R Z F A' (go step m).2 ∧ (A'.pc = C.T.Q.read + 2 → A' = B)) := by
  obtain ⟨hs, hk, n, hw⟩ := hl
  cases n with
  | zero => simp [walkZL] at hw
  | succ n =>
    obtain ⟨A₁, hA, hs1, hk1⟩ := cov_preL hb hF hz hc hh hfl hTR hs
    simp only [walkZL, List.all_eq_true] at hw
    have hw1 := hw A₁ hA
    simp only [Bool.and_eq_true, List.all_eq_true] at hw1
    obtain ⟨⟨hok, hzt⟩, hw1⟩ := hw1
    obtain ⟨r, hr1, hB⟩ := PoleTileKeep.s_kstepZ (H := H) (Z := Z) hops hT hc hp (fun hzz => PoleTileKeep.zone_of_test hs1 hzt hzz) hs1
    have hw2 := hw1 r hr1
    cases r with
    | none => simp at hw2
    | some B =>
      obtain ⟨h1, _⟩ := hB B rfl
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at hw2
      obtain ⟨⟨⟨⟨h2, hpair⟩, hrp⟩, hlw⟩, h3⟩ := hw2
      refine ⟨A₁, B, hs1, hok, h1, hpair, hrp, hlw, PipeWrites.ne_of_okRt h2 (h1.ram _ hr), ?_⟩
      by_cases hk2 : B.k = 0
      · right
        rcases h3 with (h4 | ⟨⟨h5, _⟩, h4⟩) | h4
        · rw [hk, hk2] at h4
          exact absurd rfl h4
        · obtain ⟨D, hD⟩ := cover_liveZL ht hkl h1 hk2 h4
          refine ⟨D, hD, fun hDp => absurd ?_ h5⟩
          rw [← h1.pc, hD.1.pc]
          exact hDp
        · exact ⟨B, ⟨h1, hk2, n, h4⟩, fun _ => rfl⟩
      · left
        rw [h1.fr]
        omega

end

theorem tileRead_afterL {T : Pole} {A₁ B : AS} {m : Machine} (hb : ZoneOK T) (hR : PoleTileWalk.ReadFacts T E) (hs : Sim E F A₁ m)
    (hpair : pairOK T.Q A₁ B = true) (hrp : readPF T.Q A₁ B = true) (hBpc : B.pc = T.Q.read + 2) (hsn : sideNow T.Q B = true)
    (hm : ColMap T.Q m) (hsB : Sim E F B (go step m).2) (hlow : readLow T.Q B = true) :
    TileRead T.Q (go step m).2 := by
  intro hpc hsv htile
  simp only [pairOK, Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hpair
  rcases hpair with h | ⟨h1, h2⟩
  · exact absurd hBpc h
  have hmpc : m.pc = T.Q.read := by rw [hs.pc]; exact h1
  have hnmi : m.nmiPending = false := by rw [hs.nmi]; exact h2
  have hhal : m.halted = false := hs.halted
  have hp0 : m.pc ≥ 0x8000 := by rw [hmpc]; exact hR.r0
  have hp1 : m.pc + 1 ≥ 0x8000 := by rw [hmpc]; exact hR.r1
  have hop : m.prg.get! (m.pc &&& m.prgMask).toNat = 0xB1 := by rw [hs.prg, hs.mask, hmpc]; exact hR.op
  obtain ⟨ha, hram⟩ := RoomBlocks.step_lda_izy hnmi hhal hp0 hop
  unfold readPF at hrp
  rw [hBpc, hsn] at hrp
  simp only [bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hrp
  obtain ⟨⟨⟨k3, hB2⟩, hlo⟩, hhi⟩ := hrp
  have hptr := hb.ptr
  have hs1 := hs.ram _ (show T.Q.ptrI < 2048 by omega)
  have hs2 := hs.ram _ hptr
  have a1 := TaintRun.minv_le hs1
  have a2 := TaintRun.le_maxv hs1
  have a3 := TaintRun.minv_le hs2
  have a4 := TaintRun.le_maxv hs2
  have e3 : m.y = A₁.y.v := PipeEntryRule.known_eq k3 hs.y
  have hz : RoomBlocks.operand m = E.prg.get! ((T.Q.read + 1) &&& E.mask).toNat := by
    unfold RoomBlocks.operand
    rw [hs.prg, hs.mask, hmpc]
  have hadr' : ScreenPage.readAddr m = ((m.ram.get! T.Q.ptrI).toUInt16 ||| ((m.ram.get! (T.Q.ptrI + 1)).toUInt16 <<< 8)) + m.y.toUInt16 := by
    rw [RoomBlocks.readAddr_eq hp1]
    unfold RoomBlocks.ptrZ
    rw [hz, hR.z1, hR.z2]
  unfold PoleTileFar.readMin at hlo
  unfold PoleTileFar.readMax at hhi
  have hn : (ScreenPage.readAddr m).toNat = (m.ram.get! T.Q.ptrI).toNat + 256 * (m.ram.get! (T.Q.ptrI + 1)).toNat + m.y.toNat := by
    rw [hadr', UInt16.toNat_add, SideChangeEnd.ptr_toNat, UInt8.toNat_toUInt16]
    rw [e3]
    exact Nat.mod_eq_of_lt (by omega)
  have hlt : (ScreenPage.readAddr m).toNat < 2048 := by rw [hn, e3]; omega
  have hr0 : ScreenPage.readAddr m < 0x2000 := by
    apply UInt16.lt_iff_toNat_lt.2
    have e8 : (0x2000 : UInt16).toNat = 8192 := by decide
    rw [e8]
    omega
  have hri : PoleTileWalk.readI m = (ScreenPage.readAddr m).toNat := by
    unfold PoleTileWalk.readI
    rw [UInt16.toNat_and]
    have e7 : (0x7FF : UInt16).toNat = 2 ^ 11 - 1 := by decide
    rw [e7, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hlt
  have hin' : T.Q.bufLo ≤ PoleTileWalk.readI m ∧ PoleTileWalk.readI m < T.Q.bufLo + T.Q.bufBytes := by
    rw [hri, hn, e3]
    omega
  have hy := PoleTileWalk.step_lda_izy_y hnmi hhal hp0 hp1 hop hr0
  have hat : readAt T.Q (go step m).2 = PoleTileWalk.readI m :=
    PoleTileWalk.readAt_after hp1 (by rw [hz]; exact hR.z1) (by rw [hz]; exact hR.z2) hram hy
  have hval : (go step m).2.a = m.ram.get! (PoleTileWalk.readI m) := by
    rw [ha, RoomBlocks.readVal_eq hr0]
    rfl
  have ht : PoleTiles.Tile T.Q (m.ram.get! (PoleTileWalk.readI m)) := by
    rw [← hval]
    exact htile
  have hc := hm (PoleTileWalk.readI m) hin'.1 hin'.2 ht
  have hc' : onCol T.Q (readAt T.Q (go step m).2) = true := by rw [hat]; exact hc
  refine ⟨hc', ?_⟩
  by_cases hf : ((go step m).2.ram.get! T.Q.pI).toNat + 1 < T.Q.pg
  · exfalso
    have hmn := TaintRun.minv_le (hsB.ram T.Q.pI hb.pre.pI)
    unfold readLow at hlow
    rw [hBpc, hsn] at hlow
    simp only [bne_self_eq_false, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hlow
    rcases hlow with h | ⟨⟨⟨⟨_, k1⟩, k2⟩, k3⟩, hnc⟩
    · omega
    · have e := PoleFrame.readAt_eq hb.ptr hsB k1 k2 k3
      rw [e, hnc] at hc'
      cases hc'
  · omega



/-- **The frame, with the floor.** As `PoleTileKeep.no_write_frameZ`: from a `FrameStart` with the watched bits `W` and the map `ColMap`, while each instruction
is `CleanK`, meets `PosAt`, `HypR`, `BufAt` and `FloorAt` (right after the scroll handler's call his position is at least the floor), the routine byte does not
become the pole's. No condition on the reads far from the pole: the walk's test `readLow` puts every read of the side check at most one page before the pole's, or
two pages before it at a known place out of the pole's column. -/
theorem no_write_frameZL {T : Pole} {H : HP} {L : Fl} {R : List (UInt16 × UInt16)} {Z : List Nat} {E : Env} {W : List Watch} (hp : T.Q.ptrI + 1 < 2048)
    (hc : frameCheckZL T H L R Z E W = true) (hE : E.pad = AB.top) {s : Nat → Machine} {n : Nat}
    (hs : ∀ j, j ≤ n → s (j + 1) = (go step (s j)).2) (hf : ∀ j, j ≤ n → (s j).frame ≤ (s 0).frame) (h0 : FrameStart T.G E (s 0)) (hw0 : Watched W (s 0))
    (hm0 : ColMap T.Q (s 0))
    (hh : ∀ j, j ≤ n → CleanK T.G T.K.store (s j) ∧ PosAt T.Q T.ps (s j) ∧ HypR T (s j) ∧ BufAt T.Q (s j) ∧ FloorAt T.Q L (s j)) :
    (s (n + 1)).ram.get! T.G.rtI ≠ T.G.ev := by
  have hC := frameOKZL_of_check hp hc
  obtain ⟨b, hsim⟩ := FrameKeep.sim_startK hE h0 hw0
  have hkl : (cfgOfZL T H L R Z E W).kl = (cfgOfZL T H L R Z E W).t.map knownOf := rfl
  have hT2 : 2 ≤ (2 : UInt8).toNat := by decide
  have hstart : ∃ A, LiveZL (cfgOfZL T H L R Z E W) H L R Z ((s 0).frame, 2) A (s 0) ∧ PoleTileRead.TR T.Q A (s 0) := by
    have hT0 : ∀ A : AS, Sim E ((s 0).frame, 2) A (s 0) → PoleTileRead.TR T.Q A (s 0) := by
      intro A hA hpc
      rw [← hA.pc, h0.pc] at hpc
      exact absurd hpc hC.read.idle
    cases b with
    | false => exact ⟨_, ⟨hsim, PoleTileKeep.startY_k T W false, fuelG, hC.s0⟩, hT0 _ hsim⟩
    | true => exact ⟨_, ⟨hsim, PoleTileKeep.startY_k T W true, fuelG, hC.s1⟩, hT0 _ hsim⟩
  have live : ∀ j, j ≤ n → (∃ A, LiveZL (cfgOfZL T H L R Z E W) H L R Z ((s 0).frame, 2) A (s j) ∧ PoleTileRead.TR T.Q A (s j)) ∧ ColMap T.Q (s j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨hstart, hm0⟩
    | succ j ih =>
      intro hj
      obtain ⟨⟨A, hA, hTA⟩, hmj⟩ := ih (by omega)
      obtain ⟨hh1, hp1, hr1, hb1, hfl1⟩ := hh j (by omega)
      obtain ⟨A₁, B, hs1, hok, hsB, hpair, hrp, hlw, _, h2⟩ :=
        live_stepZL hC.table hkl rfl hT2 hC.zone hC.fl hC.zh hC.rt hA hh1 hp1 hr1 hfl1 hTA
      have hmj1 := PoleTileWalk.colMap_step hs1 hok hb1 hmj
      rw [← hs j (by omega)] at hmj1
      refine ⟨?_, hmj1⟩
      rcases h2 with h2 | ⟨A', hA', hAB⟩
      · have h3 := hf (j + 1) hj
        have h4 : (s 0).frame < (s (j + 1)).frame := by rw [hs j (by omega)]; exact h2
        omega
      · refine ⟨A', by rw [hs j (by omega)]; exact hA', fun hpc hsn => ?_⟩
        have e := hAB hpc
        subst e
        rw [hs j (by omega)]
        exact tileRead_afterL hC.zone hC.read hs1 hpair hrp hpc hsn hmj hsB hlw
  obtain ⟨⟨A, hA, hTA⟩, _⟩ := live n (Nat.le_refl n)
  obtain ⟨hh1, hp1, hr1, _, hfl1⟩ := hh n (Nat.le_refl n)
  obtain ⟨_, _, _, _, _, _, _, _, h1, _⟩ := live_stepZL hC.table hkl rfl hT2 hC.zone hC.fl hC.zh hC.rt hA hh1 hp1 hr1 hfl1 hTA
  rw [← hs n (Nat.le_refl n)] at h1
  exact h1

end Walk

/-! ## Proofs: the touch's frame with the floor -/

section Touch

/-- **The touch on a real frame, at the end of the move, with the floor**: as `PoleSlot.touch_right_of_leftZS`, with the floor walk's check `floorCheck` and
the floor right after the scroll handler's call, and no condition on the reads far from the pole -/
theorem touch_right_of_leftZL {sy : Syms} {m0 m : Machine} {i : UInt8} (hc : PoleTileKeep.poleCheckZ sy m0 = true) (hcF : floorCheck sy m0 = true)
    (he : Touches sy m i)
    (h0 : FrameKeep.StartK sy m0 m) (hw : Watched (PoleTileKeep.watchB sy m0) m)
    (hk : ∀ j, CleanK (PoleTileKeep.GK sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hpk : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → PosKeep sy m0 (trace m i j))
    (hm : ColMap (spotsF sy m0) m)
    (hbuf : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → BufAt (spotsF sy m0) (trace m i j))
    (hfl : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → FloorAt (spotsF sy m0) (flOf sy m0) (trace m i j))
    (hag : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → (trace m i j).pc ∈ again sy m0 → (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j) →
        ∃ k, k ≤ n ∧ (trace m i k).pc = sy.PlayerSubs ∧ (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i k)) :
    ∃ n j, WriteStep sy m i n ∧ j ≤ n ∧ (trace m i j).pc = sy.PlayerSubs ∧ (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j) := by
  simp only [PoleTileKeep.poleCheckZ, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hp, _⟩, _⟩, _⟩ := hc
  have hp' : (spotsF sy m0).ptrI + 1 < 2048 := by simpa [ptrOK] using hp
  obtain ⟨n, hw'⟩ := he
  by_cases hx : ∃ j, j ≤ n ∧ (trace m i j).pc = sy.PlayerSubs ∧ (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j)
  · obtain ⟨j, a, b, c⟩ := hx
    exact ⟨n, j, hw', a, b, c⟩
  · exfalso
    have hn := no_write_frameZL (T := PoleTileKeep.poleY sy m0) (H := hpOf sy m0) (L := flOf sy m0) (s := trace m i) (n := n) hp' hcF rfl
      (fun j hj => PoleEntryRule.step_before hw' j hj) (fun j hj => frame_before hw' j hj)
      (by rw [PoleTileKeep.poleY_G]; exact start_with (PoleTileKeep.start_prot (h0.pad _))) hw hm
      (fun j hj => ⟨by rw [PoleTileKeep.poleY_G]; exact cleanK_with (hk j), hpk n hw' j hj, ⟨fun hs => by
        show px (spotsF sy m0) (trace m i j) < (spotsF sy m0).left
        by_cases hl : (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j)
        · exact absurd ⟨j, hj, hs, hl⟩ hx
        · exact Nat.lt_of_not_le hl, fun ha => by
        show px (spotsF sy m0) (trace m i j) < (spotsF sy m0).left
        by_cases hl : (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j)
        · exact absurd (hag n hw' j hj ha hl) hx
        · exact Nat.lt_of_not_le hl, by
        show (trace m i j).pc ∉ ([] : List UInt16)
        simp⟩, hbuf n hw' j hj, hfl n hw' j hj⟩)
    exact hn hw'.2

/-- **In the pole's range, from one whole frame, with the floor**: as `PoleSlot.inRange_of_frameZS`, with the floor walk's check and the floor, and no condition
on the reads far from the pole (no `TileSlotC`) -/
theorem inRange_of_frameZL {sy : Syms} {m0 m : Machine} {i : UInt8} {P : Int} (hc : PoleTileKeep.poleCheckZ sy m0 = true)
    (hcF : floorCheck sy m0 = true) (he : Touches sy m i)
    (h0 : FrameKeep.StartK sy m0 m) (hw : Watched (PoleTileKeep.watchB sy m0) m)
    (hk : ∀ j, CleanK (PoleTileKeep.GK sy m0) (FrameKeep.spotOf sy m0).store (trace m i j))
    (hpk : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → PosKeep sy m0 (trace m i j))
    (hm : ColMap (spotsF sy m0) m)
    (hbuf : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → BufAt (spotsF sy m0) (trace m i j))
    (hfl : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → FloorAt (spotsF sy m0) (flOf sy m0) (trace m i j))
    (hag : ∀ n, WriteStep sy m i n → ∀ j, j ≤ n → (trace m i j).pc ∈ again sy m0 → (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i j) →
        ∃ k, k ≤ n ∧ (trace m i k).pc = sy.PlayerSubs ∧ (spotsF sy m0).left ≤ px (spotsF sy m0) (trace m i k))
    (hmoved : ∀ n j, WriteStep sy m i n → j ≤ n → (trace m i j).pc = sy.PlayerSubs → P = posP sy (trace m i j)) :
    SurfaceRun.poleP sy m0 ≤ P := by
  obtain ⟨n, j, h1, h2, h3, h4⟩ := touch_right_of_leftZL hc hcF he h0 hw hk hpk hm hbuf hfl hag
  rw [hmoved n j h1 h2 h3]
  have h5 : (spotsF sy m0).left = 256 * SurfaceRun.polePage sy m0 + (PoleGrab.colX sy - 10) := rfl
  have h7 : (spotsF sy m0).xI = (sy.Player_X_Position &&& 0x7FF).toNat := rfl
  have h8 : (spotsF sy m0).pI = (sy.Player_PageLoc &&& 0x7FF).toNat := rfl
  unfold px at h4
  rw [h5, h7, h8] at h4
  unfold SurfaceRun.poleP posP peek
  omega

end Touch

end Smbrta.PoleFloor
