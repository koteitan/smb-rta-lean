import Theorems.LockWalk
import Theorems.EnemyKinds

/-!
# The place byte from the scroll handler's call to the frame's end (round 48, 1-1-e-2-10-3-39)

The place byte (`ScrollRule.places.pfs`, his place on the screen as the scroll handler reads it) is stored by its address only in the player's drawing
routine, from the byte `Rel` (his place on the screen as the routine of the relative position stores it, the operand of the load just before that store).
The routine of the relative position stores `Rel` through an index, as his pixel minus the screen's left pixel, with `X` and `Y` 0 for the player. It runs
twice in a frame: in the player's routine, before his collision with the background, which may still move him (the push, `ImpedePlayerMove`, 1 px, which
sets the side collision's timer to its value; or the vine, a store of his pixel outside the push and the clamp, which the field `posW` forbids), and again
after the enemies, just before the drawing routine.

A walk of TaintRun's abstract machine from the scroll handler's call to the frame's end carries **claims** in the state's `log`, which `Sim` does not read:
* 0: `Rel` = x − left, 1: the place byte = x − left, 2: `A` = x, 3: `A` = x − left (x his pixel, left the screen's left pixel, as bytes);
* 4: the side collision's timer is at least 2.

A claim stays over a step that writes none of its bytes (`kp1`: `StepWrites.keepOK`, or a store through an index or a pointer, whose target misses them by
`MissP`). Seven instructions make claims: `LDA zp,X` of his pixel with `X` = 0 makes 2, `SEC` keeps 2 and 3, `SBC abs` of the left pixel with the carry 1
makes 3 from 2, `STA abs,Y` to `Rel` with `Y` = 0 makes 0 from 3, `LDA abs` of `Rel` makes 3 from 0, `STA abs` to the place byte makes 1 from 3, `STY abs`
to the side collision's timer with `Y` known at least 2 makes 4 (`updP`). At the frame's end the walk asks claim 1 or claim 4 (`frame_place`).

The walk's base is that of `AreaInv` (the area data's pointer known, the parser's four offsets even), with the injury timer known 0 at the call (the drawing
routine returns early on odd frames when the injury timer is not 0), and its split has no state at a platform's entry (the field `platNo`) or at a store
of a byte of his position by its address outside the push and the clamp (the first half of `PositionKeep.PosW`). Page: `1-1/e-2-10-3-39-PlaceWalk.md`.
-/

namespace Smbrta.PlaceWalk

open TaintRun
open PipeWrites
open PipeTransitionAll (go)
open AfterKeep (walkQ1)
open AreaCastle (CP)

variable {sy : Syms}

/-! ## The places -/

/-- the places of the walk, as RAM indices: his pixel, the screen's left pixel, `Rel`, the place byte, the injury timer, the side collision's timer -/
structure PR where
  xI : Nat
  lI : Nat
  rI : Nat
  pI : Nat
  jI : Nat
  sI : Nat
  deriving Inhabited

/-- the first `STA abs` to the RAM index `t` from `a` on, in at most `n` bytes (0 if none) -/
def findSt (m0 : Machine) (t : Nat) : UInt16 → Nat → UInt16
  | _, 0 => 0
  | a, n + 1 =>
    if romByte m0 a == 0x8D && decide (AreaCastle.wordAt m0 (a + 1) < 0x2000) && (AreaCastle.wordAt m0 (a + 1) &&& 0x7FF).toNat == t then a
    else findSt m0 t (a + 1) n

/-- **The places**: his pixel (`Player_X_Position`), the left pixel and the place byte (the operands of the scroll handler, `ScrollRule.places`), `Rel` (the
operand of the load before the store of the place byte that follows the player's drawing routine's entry), the injury timer and the side collision's timer -/
def placesOf (sy : Syms) (m0 : Machine) : PR :=
  let pI := (ScrollRule.places sy m0).pfs
  let st := findSt m0 pI sy.PlayerGfxHandler 1024
  { xI := (sy.Player_X_Position &&& 0x7FF).toNat, lI := (ScrollRule.places sy m0).lx, rI := (AreaCastle.wordAt m0 (st - 2) &&& 0x7FF).toNat, pI,
    jI := (sy.InjuryTimer &&& 0x7FF).toNat, sI := SideBound.sI sy m0 }

/-! ## The claims over one step -/

/-- the operand byte and word of the instruction of `A` -/
def b1 (E : Env) (A : AS) : UInt8 := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
def w1 (E : Env) (A : AS) : UInt16 := (b1 E A).toUInt16 ||| ((E.prg.get! ((A.pc + 2) &&& E.mask).toNat).toUInt16 <<< 8)

/-- the instruction is read from the ROM -/
def inRom (A : AS) : Bool := !A.nmi && decide (0x8000 ≤ A.pc) && decide (0x8000 ≤ A.pc + 1) && decide (0x8000 ≤ A.pc + 2)

/-- the operand word is a RAM address with the index `i` -/
def wIs (E : Env) (A : AS) (i : Nat) : Bool := decide (w1 E A < 0x2000) && (w1 E A &&& 0x7FF).toNat == i

def kn0 (b : AB) : Bool := b.isK && b.v == 0

/-- `LDA zp,X` of his pixel with `X` known 0 -/
def isLdX (R : PR) (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0xB5 && kn0 A.x && (b1 E A).toNat == R.xI
/-- `SEC` -/
def isSec (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0x38
/-- `SBC abs` of the left pixel with the carry known 1 -/
def isSbcL (R : PR) (E : Env) (A : AS) : Bool :=
  inRom A && SideRange.opA E A == 0xED && wIs E A R.lI && A.p.k &&& 1 == 1 && A.p.v &&& 1 == 1
/-- `STA abs,Y` to `Rel` with `Y` known 0 -/
def isStR (R : PR) (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0x99 && kn0 A.y && wIs E A R.rI
/-- `LDA abs` of `Rel` -/
def isLdR (R : PR) (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0xAD && wIs E A R.rI
/-- `STA abs` to the place byte -/
def isStP (R : PR) (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0x8D && wIs E A R.pI
/-- `STY abs` to the side collision's timer with `Y` known at least 2 (the push's store of its value) -/
def isStyS (R : PR) (E : Env) (A : AS) : Bool := inRom A && SideRange.opA E A == 0x8C && wIs E A R.sI && A.y.isK && decide (2 ≤ A.y.v.toNat)

/-- the bytes of the claims that no store through an index or a pointer writes (asked by `MissP`): his pixel, the left pixel, the place byte, the side
collision's timer -/
def wlP (R : PR) : List Nat := [R.xI, R.lI, R.pI, R.sI]

/-- the instruction is a store through an index or a pointer, from the ROM -/
def wStore (E : Env) (A : AS) : Bool := decide (SideRange.opA E A ∈ PushTimer.wOps) && !A.nmi && decide (0x8000 ≤ A.pc)

/-- the instruction is `STA abs,Y` with the operand `Rel` (the routine of the relative position) -/
def relA (R : PR) (E : Env) (A : AS) : Bool := SideRange.opA E A == 0x99 && wIs E A R.rI

/-- the step of `A` writes no byte `i`: as far as `A` says (`StepWrites.keepOK`), or it is a store through an index or a pointer, whose target misses the
bytes of the claims (asked by `MissP`; for `Rel`, at every such store but `STA Rel,Y`). The second is tried first: `keepOK` of a store through an unknown
pointer runs over every address. -/
def kp1 (R : PR) (E : Env) (i : Nat) (A : AS) : Bool :=
  (wStore E A && (i != R.rI || !relA R E A)) || StepWrites.keepOK E (fun j => j == i) A

/-- the list of claims from five answers -/
def claims (r p a2 a3 s4 : Bool) : List Nat :=
  (if r then [0] else []) ++ (if p then [1] else []) ++ (if a2 then [2] else []) ++ (if a3 then [3] else []) ++ (if s4 then [4] else [])

theorem mem_claims : ∀ r p a2 a3 s4 : Bool, (0 ∈ claims r p a2 a3 s4 → r = true) ∧ (1 ∈ claims r p a2 a3 s4 → p = true) ∧
    (2 ∈ claims r p a2 a3 s4 → a2 = true) ∧ (3 ∈ claims r p a2 a3 s4 → a3 = true) ∧ (4 ∈ claims r p a2 a3 s4 → s4 = true) := by decide

/-- **The claims after the step of `A₁`** (from its claims) -/
def updP (R : PR) (E : Env) (A₁ : AS) : List Nat :=
  let has := fun a => A₁.log.contains a
  let kx := kp1 R E R.xI A₁
  let kl := kp1 R E R.lI A₁
  let r := if isStR R E A₁ then has 3 && kx && kl else has 0 && kx && kl && kp1 R E R.rI A₁
  let p := if isStP R E A₁ then has 3 && kx && kl else has 1 && kx && kl && kp1 R E R.pI A₁
  let a2 := (isLdX R E A₁ || (isSec E A₁ && has 2)) && kx
  let a3 := ((isSec E A₁ && has 3) || (isSbcL R E A₁ && has 2) || (isLdR R E A₁ && has 0)) && kx && kl
  let s4 := isStyS R E A₁ || (has 4 && kp1 R E R.sI A₁)
  claims r p a2 a3 s4

/-! ## The claims on a machine, and over one step -/

/-- **The claims hold** on a machine -/
def J (R : PR) (l : List Nat) (m : Machine) : Prop :=
  (0 ∈ l → m.ram.get! R.rI = m.ram.get! R.xI - m.ram.get! R.lI) ∧ (1 ∈ l → m.ram.get! R.pI = m.ram.get! R.xI - m.ram.get! R.lI) ∧
  (2 ∈ l → m.a = m.ram.get! R.xI) ∧ (3 ∈ l → m.a = m.ram.get! R.xI - m.ram.get! R.lI) ∧ (4 ∈ l → 2 ≤ (m.ram.get! R.sI).toNat)

theorem J_sub {R : PR} {l l' : List Nat} {m : Machine} (h : J R l m) (hs : ∀ a ∈ l', a ∈ l) : J R l' m :=
  ⟨fun h0 => h.1 (hs _ h0), fun h1 => h.2.1 (hs _ h1), fun h2 => h.2.2.1 (hs _ h2), fun h3 => h.2.2.2.1 (hs _ h3), fun h4 => h.2.2.2.2 (hs _ h4)⟩

theorem J_nil (R : PR) (m : Machine) : J R [] m := ⟨nofun, nofun, nofun, nofun, nofun⟩

/-- the operand word of the machine's instruction -/
def wM (m : Machine) : UInt16 :=
  (m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)

/-- the machine's instruction is `STA abs,Y` with the operand `Rel` -/
def relStB (R : PR) (m : Machine) : Bool := PipeWrites.opAt m == 0x99 && decide (wM m < 0x2000) && (wM m &&& 0x7FF).toNat == R.rI

/-- **What the walk asks of each instruction for the claims** (the second part of `MissP`): a store through an index or a pointer writes none of `wlP`, and
one that is not `STA Rel,Y` does not write `Rel` -/
def WP (R : PR) (m : Machine) : Prop := PushTimer.SideWL (wlP R) m ∧ (relStB R m = false → PushTimer.SideWL [R.rI] m)

section
open PipeTransitionAll (go_bind ba_get_set_self ba_get_set_ne)

/-! ### The CPU's steps (as in `EraseRange`, which this file cannot import: it comes after `SurfaceFrames`, which imports this file) -/

theorem tick_a (c : Nat) (m : Machine) : (go (tick c) m).2.a = m.a := by
  unfold tick
  simp only [go, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
  (repeat' split) <;> rfl

theorem tick_ram (c : Nat) (m : Machine) : (go (tick c) m).2.ram = m.ram := by
  unfold tick
  simp only [go, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure]
  (repeat' split) <;> rfl

theorem step_rom {m : Machine} {op : UInt8} {f : M Unit} (hn : m.nmiPending = false) (hh : m.halted = false) (hp : m.pc ≥ 0x8000)
    (hop : m.prg.get! (m.pc &&& m.prgMask).toNat = op) (hj : op ≠ 0x4C) (hf : opTable[op.toNat]? = some f) :
    (go step m).2 = (go (tick (cycTable.get! op.toNat).toNat) (go f { m with pc := m.pc + 1 }).2).2 := by
  rw [TaintRun.step_op hn hh hp, hop]
  unfold TaintRun.stepK
  rw [if_neg (by simp [hj])]
  rw [hf]
  rfl

theorem go_mZpx {m : Machine} (hp : m.pc ≥ 0x8000) :
    go mZpx m = ((m.prg.get! (m.pc &&& m.prgMask).toNat + m.x).toUInt16, { m with pc := m.pc + 1 }) := by
  have hf := TaintRun.fetch_rom hp
  show go (fetch >>= fun b => (get >>= fun s => pure (b + s.x).toUInt16)) m = _
  rw [go_bind, hf]
  rfl

theorem go_ldaZpx {m : Machine} (hp : m.pc ≥ 0x8000) (ht : m.trk = false) :
    (go (opLDA mZpx) m).2.a = m.ram.get! ((((m.prg.get! (m.pc &&& m.prgMask).toNat + m.x).toUInt16) &&& 0x7FF).toNat) ∧
    (go (opLDA mZpx) m).2.ram = m.ram := by
  have hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat + m.x).toUInt16) < 0x2000 := by
    have := UInt8.toNat_lt (m.prg.get! (m.pc &&& m.prgMask).toNat + m.x)
    apply UInt16.lt_iff_toNat_lt.2
    simp only [UInt8.toNat_toUInt16]
    have e : (0x2000 : UInt16).toNat = 8192 := rfl
    omega
  show (go (mZpx >>= fun ad => rd ad >>= fun v => setA v) m).2.a = _ ∧ (go (mZpx >>= fun ad => rd ad >>= fun v => setA v) m).2.ram = _
  rw [go_bind, go_mZpx hp]
  simp only []
  rw [go_bind, TaintRun.rd_ram (m := { m with pc := m.pc + 1 }) hlt ht]
  exact ⟨rfl, rfl⟩

theorem go_fetch16 {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) :
    go fetch16 m = ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8),
      { m with pc := m.pc + 1 + 1 }) := by
  have hf := TaintRun.fetch_rom hp
  have hf2 := TaintRun.fetch_rom (m := { m with pc := m.pc + 1 }) hp1
  show go (fetch >>= fun lo => fetch >>= fun hi => pure (lo.toUInt16 ||| (hi.toUInt16 <<< 8))) m = _
  rw [go_bind, hf]
  simp only []
  rw [go_bind, hf2]
  rfl

theorem add3_toNat (x y z : UInt8) : (x.toUInt16 + y.toUInt16 + z.toUInt16).toUInt8.toNat = (x.toNat + y.toNat + z.toNat) % 256 := by
  have hx := UInt8.toNat_lt x
  have hy := UInt8.toNat_lt y
  have hz := UInt8.toNat_lt z
  simp only [UInt16.toNat_toUInt8, UInt16.toNat_add, UInt8.toNat_toUInt16]
  omega

theorem not_toNat (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have := UInt8.toNat_not x
  omega

/-! ### The instructions' steps -/

/-- the operand word, read from the ROM after the opcode -/
theorem go_mAbs {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) :
    go mAbs m = ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8),
      { m with pc := m.pc + 1 + 1 }) := go_fetch16 hp hp1

/-- `LDA abs` of RAM -/
theorem go_ldaAbs {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) (ht : m.trk = false)
    (hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000) :
    (go (opLDA mAbs) m).2.a = m.ram.get! ((((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) := by
  have hf := go_mAbs hp hp1
  generalize ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = b at hlt hf ⊢
  show (go (mAbs >>= fun ad => rd ad >>= fun v => setA v) m).2.a = _
  rw [go_bind, hf]
  simp only []
  rw [go_bind, TaintRun.rd_ram (m := { m with pc := m.pc + 1 + 1 }) hlt ht]
  rfl

/-- `SBC abs` of RAM -/
theorem go_sbcAbs {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) (ht : m.trk = false)
    (hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000) :
    (go (opSBC mAbs) m).2.a = (m.a.toUInt16 + (~~~(m.ram.get! ((((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat))).toUInt16 + (m.p &&& 1).toUInt16).toUInt8 := by
  have hf := go_mAbs hp hp1
  generalize ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = b at hlt hf ⊢
  show (go (mAbs >>= fun ad => rd ad >>= fun v => adc (~~~v)) m).2.a = _
  rw [go_bind, hf]
  simp only []
  rw [go_bind, TaintRun.rd_ram (m := { m with pc := m.pc + 1 + 1 }) hlt ht]
  rfl

/-- `STA abs` to RAM -/
theorem go_staAbs {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) (ht : m.trk = false)
    (hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000) :
    (go (opSTA mAbs) m).2.ram = m.ram.set! ((((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) m.a := by
  have hf := go_mAbs hp hp1
  generalize ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = b at hlt hf ⊢
  show (go (mAbs >>= fun ad => get >>= fun s => wr ad s.a) m).2.ram = _
  rw [go_bind, hf]
  show (go (wr b m.a) { m with pc := m.pc + 1 + 1 }).2.ram = _
  unfold wr
  rw [if_pos hlt]
  simp only [go, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ht]
  rfl

/-- `STA abs,Y` to RAM -/
theorem go_staAby {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) (ht : m.trk = false)
    (hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) + m.y.toUInt16 < 0x2000) :
    (go (opSTA mAby) m).2.ram = m.ram.set! (((((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) + m.y.toUInt16) &&& 0x7FF).toNat) m.a := by
  have hf := go_mAbs hp hp1
  generalize ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = b at hlt hf ⊢
  have hm : go mAby m = (b + m.y.toUInt16, { m with pc := m.pc + 1 + 1 }) := by
    show go (fetch16 >>= fun b => get >>= fun s => pure (b + s.y.toUInt16)) m = _
    rw [go_bind]
    have hf' : go fetch16 m = (b, { m with pc := m.pc + 1 + 1 }) := hf
    rw [hf']
    rfl
  show (go (mAby >>= fun ad => get >>= fun s => wr ad s.a) m).2.ram = _
  rw [go_bind, hm]
  show (go (wr (b + m.y.toUInt16) m.a) { m with pc := m.pc + 1 + 1 }).2.ram = _
  unfold wr
  rw [if_pos hlt]
  simp only [go, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ht]
  rfl

/-- `SEC` keeps `A` and RAM -/
theorem go_sec (m : Machine) : (go opSEC m).2.a = m.a ∧ (go opSEC m).2.ram = m.ram := ⟨rfl, rfl⟩

/-- `SBC` with the carry 1 is the subtraction -/
theorem sbc1 (a v : UInt8) : (a.toUInt16 + (~~~v).toUInt16 + (1 : UInt8).toUInt16).toUInt8 = a - v := by
  apply UInt8.toNat_inj.1
  rw [add3_toNat, not_toNat, UInt8.toNat_sub]
  have := UInt8.toNat_lt v
  have := UInt8.toNat_lt a
  have e : (1 : UInt8).toNat = 1 := rfl
  rw [e]
  omega

end

/-! ### The instructions on a machine that a state covers -/

section
variable {E : Env} {F : Nat × UInt8}

theorem pc2 (a : UInt16) : a + 1 + 1 = a + 2 := by rw [UInt16.add_assoc]; rfl

/-- the facts of an instruction read from the ROM -/
theorem rom_facts {A : AS} {m : Machine} (hs : Sim E F A m) (h : inRom A = true) :
    m.nmiPending = false ∧ m.halted = false ∧ m.pc ≥ 0x8000 ∧ m.pc + 1 ≥ 0x8000 ∧ m.pc + 1 + 1 ≥ 0x8000 ∧ m.trk = false := by
  simp only [inRom, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, h1⟩, h2⟩, h3⟩ := h
  refine ⟨by rw [hs.nmi]; exact hn, hs.halted, by rw [hs.pc]; exact h1, by rw [hs.pc]; exact h2, ?_, hs.trk⟩
  rw [hs.pc, pc2]
  exact h3

theorem op_eq {A : AS} {m : Machine} (hs : Sim E F A m) : m.prg.get! (m.pc &&& m.prgMask).toNat = SideRange.opA E A := by
  rw [hs.prg, hs.mask, hs.pc]
  rfl

theorem b1_eq {A : AS} {m : Machine} (hs : Sim E F A m) : m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat = b1 E A := by
  rw [hs.prg, hs.mask, hs.pc]
  rfl

theorem w1_eq {A : AS} {m : Machine} (hs : Sim E F A m) :
    ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = w1 E A := by
  unfold w1 b1
  rw [hs.prg, hs.mask, hs.pc, pc2]

theorem wIs_lt {A : AS} {i : Nat} (h : wIs E A i = true) : w1 E A < 0x2000 ∧ (w1 E A &&& 0x7FF).toNat = i := by
  simp only [wIs, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h

theorem zp_fin : ∀ n : Fin 256, ((n.val.toUInt8 + 0).toUInt16 &&& 0x7FF).toNat = n.val := by decide +kernel

theorem zp_idx (b : UInt8) : ((b + 0).toUInt16 &&& 0x7FF).toNat = b.toNat := by
  have k := zp_fin ⟨b.toNat, b.toNat_lt⟩
  simp only [UInt8.ofNat_toNat] at k
  exact k

theorem kn0_eq {b : AB} {x : UInt8} (h : kn0 b = true) (hm : b.mem x) : x = 0 := by
  simp only [kn0, Bool.and_eq_true, beq_iff_eq] at h
  rw [TaintRun.isK_eq h.1 hm, h.2]

set_option maxRecDepth 100000 in
theorem step_ldX {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (h : isLdX R E A = true) : (go step m).2.a = m.ram.get! R.xI := by
  simp only [isLdX, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, hop⟩, hx⟩, hb⟩ := h
  obtain ⟨hn, hh, hp, hp1, _, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  rw [step_rom (f := opLDA mZpx) hn hh hp hop' (by decide) rfl, tick_a]
  rw [(go_ldaZpx (m := { m with pc := m.pc + 1 }) hp1 ht).1]
  show m.ram.get! (((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat + m.x).toUInt16 &&& 0x7FF).toNat) = _
  rw [b1_eq hs, kn0_eq hx hs.x, zp_idx, hb]

set_option maxRecDepth 100000 in
theorem step_sec {A : AS} {m : Machine} (hs : Sim E F A m) (h : isSec E A = true) : (go step m).2.a = m.a := by
  simp only [isSec, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr, hop⟩ := h
  obtain ⟨hn, hh, hp, _, _, _⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  rw [step_rom (f := opSEC) hn hh hp hop' (by decide) rfl, tick_a]
  rfl

set_option maxRecDepth 100000 in
theorem step_sbcL {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (h : isSbcL R E A = true) : (go step m).2.a = m.a - m.ram.get! R.lI := by
  simp only [isSbcL, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr, hop⟩, hw⟩, hk⟩, hv⟩ := h
  obtain ⟨hn, hh, hp, hp1, hp2, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  obtain ⟨hlt, hidx⟩ := wIs_lt hw
  have hlt' : ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000 := by
    rw [w1_eq hs]; exact hlt
  rw [step_rom (f := opSBC mAbs) hn hh hp hop' (by decide) rfl, tick_a]
  rw [go_sbcAbs (m := { m with pc := m.pc + 1 }) hp1 hp2 ht hlt']
  show (m.a.toUInt16 + (~~~(m.ram.get! ((((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat))).toUInt16 + (m.p &&& 1).toUInt16).toUInt8 = _
  have hc : m.p &&& 1 = 1 := by rw [TaintRun.bit_eq hs.p hk, hv]
  rw [w1_eq hs, hidx, hc, sbc1]

set_option maxRecDepth 100000 in
theorem step_ldR {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (h : isLdR R E A = true) : (go step m).2.a = m.ram.get! R.rI := by
  simp only [isLdR, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hr, hop⟩, hw⟩ := h
  obtain ⟨hn, hh, hp, hp1, hp2, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  obtain ⟨hlt, hidx⟩ := wIs_lt hw
  have hlt' : ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000 := by
    rw [w1_eq hs]; exact hlt
  rw [step_rom (f := opLDA mAbs) hn hh hp hop' (by decide) rfl, tick_a]
  rw [go_ldaAbs (m := { m with pc := m.pc + 1 }) hp1 hp2 ht hlt']
  show m.ram.get! ((((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) = _
  rw [w1_eq hs, hidx]

set_option maxRecDepth 100000 in
theorem step_stR {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (hi : R.rI < 2048) (h : isStR R E A = true) :
    (go step m).2.ram.get! R.rI = m.a := by
  simp only [isStR, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hr, hop⟩, hy⟩, hw⟩ := h
  obtain ⟨hn, hh, hp, hp1, hp2, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  obtain ⟨hlt, hidx⟩ := wIs_lt hw
  have hy0 : m.y = 0 := kn0_eq hy hs.y
  have e0 : (w1 E A) + m.y.toUInt16 = w1 E A := by rw [hy0]; exact UInt16.add_zero _
  have hlt' : ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) + m.y.toUInt16 < 0x2000 := by
    rw [w1_eq hs, e0]; exact hlt
  rw [step_rom (f := opSTA mAby) hn hh hp hop' (by decide) rfl, tick_ram]
  rw [go_staAby (m := { m with pc := m.pc + 1 }) hp1 hp2 ht hlt']
  show (m.ram.set! (((((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) + m.y.toUInt16) &&& 0x7FF).toNat) m.a).get! R.rI = _
  rw [w1_eq hs, e0, hidx]
  exact PipeTransitionAll.ba_get_set_self _ _ _ (by rw [hs.size]; exact hi)

set_option maxRecDepth 100000 in
theorem step_stP {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (hi : R.pI < 2048) (h : isStP R E A = true) :
    (go step m).2.ram.get! R.pI = m.a := by
  simp only [isStP, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hr, hop⟩, hw⟩ := h
  obtain ⟨hn, hh, hp, hp1, hp2, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  obtain ⟨hlt, hidx⟩ := wIs_lt hw
  have hlt' : ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000 := by
    rw [w1_eq hs]; exact hlt
  rw [step_rom (f := opSTA mAbs) hn hh hp hop' (by decide) rfl, tick_ram]
  rw [go_staAbs (m := { m with pc := m.pc + 1 }) hp1 hp2 ht hlt']
  show (m.ram.set! ((((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) m.a).get! R.pI = _
  rw [w1_eq hs, hidx]
  exact PipeTransitionAll.ba_get_set_self _ _ _ (by rw [hs.size]; exact hi)

/-- **A store through an index or a pointer misses the bytes `l`**, where `PushTimer.SideWL` holds: it writes only its target (as `EnemyKinds.izy_wl`) -/
theorem w_wl {A : AS} {m : Machine} (hs : Sim E F A m) (hop : SideRange.opA E A ∈ PushTimer.wOps) (hn : A.nmi = false)
    (hp : 0x8000 ≤ A.pc) {l : List Nat} (hw : PushTimer.SideWL l m) {i : Nat} (hi : i ∈ l) : i ∉ StepWrites.stepLocs m := by
  intro hloc
  have hn' : m.nmiPending = false := by rw [hs.nmi]; exact hn
  have hp' : 0x8000 ≤ m.pc := by rw [hs.pc]; exact hp
  have hopm : m.prg.get! (m.pc &&& m.prgMask).toNat = SideRange.opA E A := op_eq hs
  obtain ⟨c, a, hwd, hwt⟩ := PushTimer.w_md _ hop m
  unfold StepWrites.stepLocs at hloc
  rw [if_neg (by simp [hn']), if_neg (by simp [hs.halted]), PositionWriters.fetchP hp'] at hloc
  dsimp only at hloc
  rw [hopm, hwd] at hloc
  simp only [StepWrites.Wr.locs] at hloc
  have hop2 : PipeWrites.opAt m = SideRange.opA E A := hopm
  unfold StepWrites.ramIdx at hloc
  split at hloc
  · rename_i hlt
    simp only [List.mem_singleton] at hloc
    exact hw _ (by rw [hop2]; exact hwt) hlt (hloc ▸ hi)
  · simp at hloc

theorem relStB_eq {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) : relStB R m = relA R E A := by
  unfold relStB relA wIs wM
  rw [w1_eq hs]
  have e : PipeWrites.opAt m = SideRange.opA E A := op_eq hs
  rw [e, Bool.and_assoc]

theorem kp1_ok {R : PR} {A₁ : AS} {m : Machine} (hs : Sim E F A₁ m) (hw : WP R m) {i : Nat}
    (hi : i ∈ R.rI :: wlP R) (h : kp1 R E i A₁ = true) : (go step m).2.ram.get! i = m.ram.get! i := by
  unfold kp1 at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hws, hir⟩ := h
    simp only [wStore, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hws
    obtain ⟨⟨hop, hn⟩, hp⟩ := hws
    apply StepWrites.step_ram m i
    by_cases hri : i = R.rI
    · subst hri
      have hrel : relA R E A₁ = false := by simpa using hir
      exact w_wl hs hop hn hp (hw.2 (by rw [relStB_eq hs]; exact hrel)) (List.mem_singleton_self _)
    · have hi' : i ∈ wlP R := by
        rcases List.mem_cons.1 hi with e | e
        · exact absurd e hri
        · exact e
      exact w_wl hs hop hn hp hw.1 hi'
  · exact StepWrites.keep_step hs h i (by simp)

/-- `STY abs` to RAM -/
theorem go_styAbs {m : Machine} (hp : m.pc ≥ 0x8000) (hp1 : m.pc + 1 ≥ 0x8000) (ht : m.trk = false)
    (hlt : ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000) :
    (go (opSTY mAbs) m).2.ram = m.ram.set! ((((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) m.y := by
  have hf := go_mAbs hp hp1
  generalize ((m.prg.get! (m.pc &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) = b at hlt hf ⊢
  show (go (mAbs >>= fun ad => get >>= fun s => wr ad s.y) m).2.ram = _
  rw [PipeTransitionAll.go_bind, hf]
  show (go (wr b m.y) { m with pc := m.pc + 1 + 1 }).2.ram = _
  unfold wr
  rw [if_pos hlt]
  simp only [go, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, ht]
  rfl

set_option maxRecDepth 100000 in
theorem step_styS {R : PR} {A : AS} {m : Machine} (hs : Sim E F A m) (hi : R.sI < 2048) (h : isStyS R E A = true) :
    2 ≤ ((go step m).2.ram.get! R.sI).toNat := by
  simp only [isStyS, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hr, hop⟩, hw⟩, hyk⟩, hy2⟩ := h
  obtain ⟨hn, hh, hp, hp1, hp2, ht⟩ := rom_facts hs hr
  have hop' := (op_eq hs).trans hop
  obtain ⟨hlt, hidx⟩ := wIs_lt hw
  have hlt' : ((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 ||| ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) < 0x2000 := by
    rw [w1_eq hs]; exact hlt
  rw [step_rom (f := opSTY mAbs) hn hh hp hop' (by decide) rfl, tick_ram]
  rw [go_styAbs (m := { m with pc := m.pc + 1 }) hp1 hp2 ht hlt']
  show 2 ≤ ((m.ram.set! ((((m.prg.get! ((m.pc + 1) &&& m.prgMask).toNat).toUInt16 |||
      ((m.prg.get! ((m.pc + 1 + 1) &&& m.prgMask).toNat).toUInt16 <<< 8)) &&& 0x7FF).toNat) m.y).get! R.sI).toNat
  rw [w1_eq hs, hidx, PipeTransitionAll.ba_get_set_self _ _ _ (by rw [hs.size]; exact hi), TaintRun.isK_eq hyk hs.y]
  exact hy2

/-- **The claims after a step hold**, from the claims before it -/
theorem updP_ok {R : PR} {A₁ : AS} {m : Machine} (hr : R.rI < 2048) (hp : R.pI < 2048) (hsI : R.sI < 2048) (hs : Sim E F A₁ m) (hJ : J R A₁.log m)
    (hw : WP R m) : J R (updP R E A₁) (go step m).2 := by
  have keep : ∀ i, i ∈ R.rI :: wlP R → kp1 R E i A₁ = true → (go step m).2.ram.get! i = m.ram.get! i := fun i hi h => kp1_ok hs hw hi h
  have mx : R.xI ∈ R.rI :: wlP R := by simp [wlP]
  have ml : R.lI ∈ R.rI :: wlP R := by simp [wlP]
  have mr : R.rI ∈ R.rI :: wlP R := by simp [wlP]
  have mp : R.pI ∈ R.rI :: wlP R := by simp [wlP]
  have ms : R.sI ∈ R.rI :: wlP R := by simp [wlP]
  have has : ∀ a, A₁.log.contains a = true → a ∈ A₁.log := fun a h => List.contains_iff_mem.1 h
  obtain ⟨c0, c1, c2, c3, c4⟩ := mem_claims
    (if isStR R E A₁ then A₁.log.contains 3 && kp1 R E R.xI A₁ && kp1 R E R.lI A₁ else A₁.log.contains 0 && kp1 R E R.xI A₁ && kp1 R E R.lI A₁ && kp1 R E R.rI A₁)
    (if isStP R E A₁ then A₁.log.contains 3 && kp1 R E R.xI A₁ && kp1 R E R.lI A₁ else A₁.log.contains 1 && kp1 R E R.xI A₁ && kp1 R E R.lI A₁ && kp1 R E R.pI A₁)
    ((isLdX R E A₁ || (isSec E A₁ && A₁.log.contains 2)) && kp1 R E R.xI A₁)
    (((isSec E A₁ && A₁.log.contains 3) || (isSbcL R E A₁ && A₁.log.contains 2) || (isLdR R E A₁ && A₁.log.contains 0)) && kp1 R E R.xI A₁ && kp1 R E R.lI A₁)
    (isStyS R E A₁ || (A₁.log.contains 4 && kp1 R E R.sI A₁))
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_, fun h3 => ?_, fun h4 => ?_⟩
  · have e := c0 h0
    by_cases hst : isStR R E A₁ = true
    · rw [if_pos hst] at e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨k3, kx⟩, kl⟩ := e
      rw [step_stR hs hr hst, keep _ mx kx, keep _ ml kl]
      exact hJ.2.2.2.1 (has _ k3)
    · rw [if_neg hst] at e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨⟨k0, kx⟩, kl⟩, kr⟩ := e
      rw [keep _ mr kr, keep _ mx kx, keep _ ml kl]
      exact hJ.1 (has _ k0)
  · have e := c1 h1
    by_cases hst : isStP R E A₁ = true
    · rw [if_pos hst] at e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨k3, kx⟩, kl⟩ := e
      rw [step_stP hs hp hst, keep _ mx kx, keep _ ml kl]
      exact hJ.2.2.2.1 (has _ k3)
    · rw [if_neg hst] at e
      simp only [Bool.and_eq_true] at e
      obtain ⟨⟨⟨k1, kx⟩, kl⟩, kq⟩ := e
      rw [keep _ mp kq, keep _ mx kx, keep _ ml kl]
      exact hJ.2.1 (has _ k1)
  · have e := c2 h2
    simp only [Bool.and_eq_true, Bool.or_eq_true] at e
    obtain ⟨e1, kx⟩ := e
    rw [keep _ mx kx]
    rcases e1 with hl | ⟨hc, k2⟩
    · exact step_ldX hs hl
    · rw [step_sec hs hc]
      exact hJ.2.2.1 (has _ k2)
  · have e := c3 h3
    simp only [Bool.and_eq_true, Bool.or_eq_true] at e
    obtain ⟨⟨e1, kx⟩, kl⟩ := e
    rw [keep _ mx kx, keep _ ml kl]
    rcases e1 with (⟨hc, k3⟩ | ⟨hb, k2⟩) | ⟨hl, k0⟩
    · rw [step_sec hs hc]
      exact hJ.2.2.2.1 (has _ k3)
    · rw [step_sbcL hs hb, hJ.2.2.1 (has _ k2)]
    · rw [step_ldR hs hl]
      exact hJ.1 (has _ k0)

  · have e := c4 h4
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with hy | ⟨k4, ks⟩
    · exact step_styS hs hsI hy
    · rw [keep _ ms ks]
      exact hJ.2.2.2.2 (has _ k4)
end

/-! ## The walk -/

structure CfgP where
  E : Env
  ops : Array (AM Unit)
  S : FrameKeep.Spot
  G : PipeWrites.Guard
  t : Array AS
  kl : Array (List Nat)
  idx : Std.HashMap Nat (List Nat)
  cut : ByteArray
  /-- the table's key of a state: no part of the proof -/
  key : AS → Nat
  sp : AS → List AS
  fb : List Nat
  R : PR

/-- the pieces of a step: `FrameKeep.preK`, the split `sp`, each piece with the claims of `A` -/
def piecesP (C : CfgP) (A : AS) : List AS :=
  ((FrameKeep.preK C.S C.G A).flatMap C.sp).map fun B => { B with log := A.log }

/-- `updP`, with no work when there is no claim and the step makes none (the first half of the frame) -/
def updQ (R : PR) (E : Env) (A₁ : AS) : List Nat := if A₁.log.isEmpty && !isLdX R E A₁ && !isStyS R E A₁ then [] else updP R E A₁

theorem updQ_ok {E : Env} {F : Nat × UInt8} {R : PR} {A₁ : AS} {m : Machine} (hr : R.rI < 2048) (hp : R.pI < 2048) (hsI : R.sI < 2048)
    (hs : Sim E F A₁ m) (hJ : J R A₁.log m) (hw : WP R m) : J R (updQ R E A₁) (go step m).2 := by
  unfold updQ
  split
  · exact J_nil _ _
  · exact updP_ok hr hp hsI hs hJ hw

/-- the state after the step of the piece `A₁` to `B0`: `SideAcross.fixP` and the claims after the step -/
def nextP (C : CfgP) (A₁ B0 : AS) : AS := { SideAcross.fixP C.E C.fb A₁ B0 with log := updQ C.R C.E A₁ }

/-- `B` is covered by a state of the table: its known bits, and the table state's claims are claims of `B` -/
def coverP (C : CfgP) (B : AS) : Bool :=
  (C.idx.getD (C.key B) []).any fun i =>
    match C.t[i]?, C.kl[i]? with
    | some D, some l => PipeWrites.leK B D l && D.log.all B.log.contains
    | _, _ => false

/-- **The walk**: from `A`, step by step, until each path stops at a store to a byte of `l` by its address, comes to a state of the table, or ends the frame
with the claim on the place byte -/
def walkP (C : CfgP) (l : List Nat) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => FrameKeep.storesTo l C.E.prg C.E.mask A.pc || ((piecesP C A).all fun A₁ =>
    !isRkDec C.E A₁.pc (LagFrames.opOf C.E A₁) && (FrameKeep.kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B0 =>
      if (nextP C A₁ B0).k == A.k then (C.cut.get! (nextP C A₁ B0).pc.toNat != 0 && coverP C (nextP C A₁ B0)) || walkP C l n (nextP C A₁ B0)
      else (nextP C A₁ B0).log.contains 1 || (nextP C A₁ B0).log.contains 4)

/-- the table's check: from each state of the table, the walk succeeds -/
def tableOKP (C : CfgP) (l : List Nat) (Fu : Nat) : Bool := C.t.all (walkP C l Fu)

section
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {C : CfgP} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- `A` covers `m` with its claims, and a walk from `A` succeeds -/
def LiveP (C : CfgP) (l : List Nat) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ J C.R A.log m ∧ ∃ n, walkP C l n A = true

theorem cover_liveP (ht : tableOKP C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) {B : AS} {m : Machine} (hs : Sim C.E F B m)
    (hk : J C.R B.log m) (h : coverP C B = true) : ∃ D, LiveP C l F D m ∧ D.k = B.k := by
  unfold coverP at h
  obtain ⟨i, _, h2⟩ := List.any_eq_true.1 h
  split at h2
  · rename_i D l' e1 e2
    obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 e1
    have hl : l' = PipeWrites.knownOf D := by
      rw [hkl] at e2
      rw [Array.getElem?_map, e1] at e2
      exact (Option.some.inj e2).symm
    rw [hl] at h2
    simp only [Bool.and_eq_true] at h2
    have hle := PipeWrites.leK_le h2.1
    have hkD : J C.R D.log m := J_sub hk (fun j hj => List.contains_iff_mem.1 (List.all_eq_true.1 h2.2 j hj))
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨D, ⟨sim_le hle hs, hkD, Fu, hall⟩, (PipeWrites.le_k hle).symm⟩
  · cases h2

theorem cov_piecesP {H : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) {A : AS} {m : Machine} (hc : FrameKeep.CleanK C.G C.S.store m) (hH : H m)
    (hs : Sim C.E F A m) : ∃ A₁ ∈ piecesP C A, Sim C.E F A₁ m ∧ A₁.k = A.k ∧ A₁.log = A.log := by
  obtain ⟨A₀, hA0, hs0, hk0⟩ := FrameKeep.cov_preK hc hs
  obtain ⟨A₂, hA2, hs2, hk2⟩ := hsp A₀ m hH hs0
  exact ⟨{ A₂ with log := A.log }, List.mem_map.2 ⟨A₂, List.mem_flatMap.2 ⟨A₀, hA0, hA2⟩, rfl⟩, { hs2 with }, hk2.trans hk0, rfl⟩

theorem nextP_ok {A₁ B0 : AS} {m : Machine} (hr : C.R.rI < 2048) (hp : C.R.pI < 2048) (hsI : C.R.sI < 2048) (hfb : ∀ i ∈ C.fb, i < 2048)
    (hs1 : Sim C.E F A₁ m) (hk1 : J C.R A₁.log m) (hw : WP C.R m) (hB : Sim C.E F B0 (go step m).2) :
    Sim C.E F (nextP C A₁ B0) (go step m).2 ∧ J C.R (nextP C A₁ B0).log (go step m).2 ∧ (nextP C A₁ B0).k = B0.k := by
  have hB1 := SideAcross.fixP_sim hfb hs1 hB
  have hB2 : Sim C.E F { SideAcross.fixP C.E C.fb A₁ B0 with log := updQ C.R C.E A₁ } (go step m).2 := { hB1 with }
  exact ⟨hB2, updQ_ok hr hp hsI hs1 hk1 hw, SideAcross.fixP_k _ _ _ _⟩

/-- **One step of the walk**: the next machine is covered by a live state in the same frame, or it starts the next frame with claim 1 or claim 4 -/
theorem live_stepP {H : Machine → Prop} (hr : C.R.rI < 2048) (hp : C.R.pI < 2048) (hsI : C.R.sI < 2048) (hfb : ∀ i ∈ C.fb, i < 2048)
    (hsp : SideAcross.CovH C.E F H C.sp)
    (ht : tableOKP C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray) {A : AS} {m : Machine}
    (hl : LiveP C l F A m) (hh : FrameKeep.CleanK C.G C.S.store m) (hH : H m) (hw : WP C.R m)
    (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false) :
    (∃ A', LiveP C l F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot) ∨
      ((go step m).2.frame = m.frame + 1 ∧ (J C.R [1] (go step m).2 ∨ J C.R [4] (go step m).2)) := by
  obtain ⟨hs, hk, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkP] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    simp only [walkP, hx', Bool.false_or] at hw0
    obtain ⟨A₁, hA, hs1, hk1, hl1⟩ := cov_piecesP hsp hh hH hs
    have hk1' : J C.R A₁.log m := by rw [hl1]; exact hk
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw0
    obtain ⟨hd, hw2⟩ := hw0 A₁ hA
    obtain ⟨r, hr', hB⟩ := AfterKeep.s_kstepL hops hd hh hs1
    have hw3 := hw2 r hr'
    cases r with
    | none => simp at hw3
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      obtain ⟨n1, n2, n3⟩ := nextP_ok (C := C) hr hp hsI hfb hs1 hk1' hw h1
      dsimp only at hw3
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        have e : (nextP C A₁ B).k = A.k := by rw [n3, k1, hk1]
        rw [if_pos (by simp [e])] at hw3
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw3
        rcases hw3 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hkD⟩ := cover_liveP ht hkl n1 n2 h3
          exact ⟨D, hD, by rw [hkD, e], k2, k3⟩
        · exact ⟨_, ⟨n1, n2, n, h3⟩, e, k2, k3⟩
      · right
        have e : (nextP C A₁ B).k ≠ A.k := by rw [n3, k1, hk1]; omega
        rw [if_neg (by simp [e])] at hw3
        refine ⟨k2, ?_⟩
        rcases Bool.or_eq_true_iff.1 hw3 with h1 | h4
        · exact Or.inl (J_sub n2 (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact List.contains_iff_mem.1 h1))
        · exact Or.inr (J_sub n2 (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact List.contains_iff_mem.1 h4))

/-- **The walk from `k` to the frame's end**: the machine at the frame's end has the place byte equal to his pixel minus the left pixel. `CleanK` of the
walk's guard and the split's condition `H` are asked of each instruction from `k` on, in the frame. -/
theorem okP_all {H : Machine → Prop} (hr : C.R.rI < 2048) (hp : C.R.pI < 2048) (hsI : C.R.sI < 2048) (hfb : ∀ i ∈ C.fb, i < 2048)
    (hsp : SideAcross.CovH C.E F H C.sp)
    (ht : tableOKP C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray)
    {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkP C l Fu' A = true) (hs : Sim C.E F A (trace m i k)) (hk : J C.R A.log (trace m i k))
    (hf : (trace m i k).frame = m.frame) (hd : m.fdot + 3 * k ≤ (trace m i k).fdot)
    (hcl : ∀ j, k ≤ j → (trace m i j).frame = m.frame → FrameKeep.CleanK C.G C.S.store (trace m i j))
    (hH : ∀ j, k ≤ j → (trace m i j).frame = m.frame → H (trace m i j))
    (hW : ∀ j, k ≤ j → (trace m i j).frame = m.frame → WP C.R (trace m i j))
    (hx : ∀ j, FrameKeep.storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) :
    J C.R [1] (frame m i) ∨ J C.R [4] (frame m i) := by
  have key : ∀ d, (∃ A, LiveP C l F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame ∧ m.fdot + 3 * (k + d) ≤ (trace m i (k + d)).fdot) ∨
      ((trace m i (k + d)).frame = m.frame + 1 ∧ (J C.R [1] (trace m i (k + d)) ∨ J C.R [4] (trace m i (k + d)))) := by
    intro d
    induction d with
    | zero => exact Or.inl ⟨A, ⟨hs, hk, Fu', hw⟩, hf, hd⟩
    | succ d ih =>
      rcases ih with ⟨A, h1, h2, h3⟩ | ⟨h1, h4⟩
      · have hh := h1.1.halted
        have hn : ¬ (((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true) := by simp [h2, hh]
        have e : trace m i (k + (d + 1)) = (go step (trace m i (k + d))).2 := by
          show PipeEntryRule.nxt (m.frame + 1) (trace m i (k + d)) = _
          simp only [PipeEntryRule.nxt, if_neg hn]
        rw [e]
        rcases live_stepP hr hp hsI hfb hsp ht hkl hops h1 (hcl (k + d) (by omega) h2) (hH (k + d) (by omega) h2) (hW (k + d) (by omega) h2) (hx (k + d)) with
          ⟨A', a1, _, a3, a4⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨A', a1, by rw [a3, h2], by omega⟩
        · exact Or.inr ⟨by rw [a1, h2], a2⟩
      · have hst : ((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true := by simp [h1]
        rw [show k + (d + 1) = k + d + 1 by omega, PipeEntryRule.trace_stop hst 1]
        exact Or.inr ⟨h1, h4⟩
  have hk' : k < fuelPerFrame := by
    have a1 := hs.hi
    have a2 := hs.lim
    have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
    omega
  rw [PipeEntryRule.frame_trace]
  rcases key (fuelPerFrame - k) with ⟨A, h1, _, h4⟩ | ⟨_, h4⟩
  · exfalso
    rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega] at h1 h4
    have a1 := h1.1.hi
    have a2 := h1.1.lim
    have a3 : dotsPerFrame ≤ 3 * fuelPerFrame := by decide
    omega
  · rw [show k + (fuelPerFrame - k) = fuelPerFrame by omega] at h4
    exact h4

end

/-! ## The search (no part of the proof) -/

/-- the search's state: the table being made, and what it counts -/
structure SP where
  X : SG := {}
  fails : Std.HashMap Nat Nat := {}
  ends : Nat := 0
  endBad : Nat := 0
  steps : Nat := 0
  /-- the places where a path loses a claim (pc * 8 + claim) -/
  lost : Std.HashMap Nat Nat := {}
  /-- the places where a path makes a claim (pc * 8 + claim) -/
  made : Std.HashMap Nat Nat := {}
  /-- the places of the paths that end without claim 1 or claim 4: the last place of the path -/
  endPcs : Std.HashMap Nat Nat := {}
  /-- the paths that end without claim 1 (the place byte), with or without claim 4 -/
  endNo1 : Nat := 0

/-- the search's step into the table: joins keep the claims of both; after two joins at a key the time's bound is widened to the guard's latest time (as
`SideRange.routeB`) -/
def routeP (G : Guard) (norm : AS → AS) (key : AS → Nat) (X : SG) (B0 : AS) : SG :=
  let B := norm B0
  let K := key B
  match X.done[K]? with
  | some (D, l0) =>
    let l := l0.getD (knownOf D)
    if leK B D l && D.log.all B.log.contains then { X with multi := X.multi.insert K (), done := X.done.insert K (D, some l) } else
    let J0 := { joinK D B l with log := D.log.filter B.log.contains }
    let c := X.arr.getD K 0
    let J := if c < 2 || G.late < J0.hi || J0.pc == G.idle || J0.vb then J0 else { J0 with hi := G.late }
    let l' := l.filter fun i => J.kn.get! i != 0
    { X with pending := X.pending.insert K J, done := X.done.insert K (J, some l'), multi := X.multi.insert K (), arr := X.arr.insert K (c + 1) }
  | none => { X with pending := X.pending.insert K B, done := X.done.insert K (B, none) }

/-- one path of the search, with the steps of `walkP` -/
def runP (C : CfgP) (l : List Nat) (norm : AS → AS) (T0 : SP) (A0 : AS) : SP := Id.run do
  let mut T := T0
  let mut cur := A0
  let mut run := 0
  while true do
    if FrameKeep.storesTo l C.E.prg C.E.mask cur.pc then break
    let mut good : List AS := []
    for A1 in piecesP C cur do
      if isRkDec C.E A1.pc (LagFrames.opOf C.E A1) then
        T := { T with fails := T.fails.insert A1.pc.toNat (T.fails.getD A1.pc.toNat 0 + 1) }
      for r in FrameKeep.kstep C.S C.G C.E C.ops A1 do
        T := { T with steps := T.steps + 1 }
        match r with
        | none => T := { T with fails := T.fails.insert A1.pc.toNat (T.fails.getD A1.pc.toNat 0 + 1) }
        | some B0 =>
          let B := nextP C A1 B0
          for a in [0, 1, 2, 3, 4] do
            if A1.log.contains a && !B.log.contains a then
              T := { T with lost := T.lost.insert (A1.pc.toNat * 8 + a) (T.lost.getD (A1.pc.toNat * 8 + a) 0 + 1) }
            if !A1.log.contains a && B.log.contains a then
              T := { T with made := T.made.insert (A1.pc.toNat * 8 + a) (T.made.getD (A1.pc.toNat * 8 + a) 0 + 1) }
          if B.k != cur.k then
            T := { T with ends := T.ends + 1 }
            if !B.log.contains 1 then T := { T with endNo1 := T.endNo1 + 1 }
            if !(B.log.contains 1 || B.log.contains 4) then
              T := { T with endBad := T.endBad + 1, endPcs := T.endPcs.insert A1.pc.toNat (T.endPcs.getD A1.pc.toNat 0 + 1) }
          else good := B :: good
    match good with
    | [b] =>
      if (T.X.leaders[b.pc.toNat]?).isNone && run < 64 && b.pc != C.G.je &&
          (b.pc.toNat == cur.pc.toNat + 1 || b.pc.toNat == cur.pc.toNat + 2 || b.pc.toNat == cur.pc.toNat + 3) then
        cur := b
        run := run + 1
        continue
      else pure ()
    | _ => pure ()
    for b in good do
      -- the table is taken out of `T` before it is changed, so that its maps are changed in place (as `SideAcross.runI`)
      let X := T.X
      T := { T with X := {} }
      T := { T with X := routeP C.G norm C.key { X with leaders := X.leaders.insert b.pc.toNat () } b }
    break
  return T

/-- the search from `starts`, with at most `cap` pending states taken -/
def searchP (C : CfgP) (l : List Nat) (norm : AS → AS) (starts : List AS) (cap : Nat) : SP := Id.run do
  let mut T : SP := { X := starts.foldl (routeP C.G norm C.key) {} }
  let mut n := 0
  while n < cap do
    n := n + 1
    match T.X.pending.minEntry? with
    | none => break
    | some (k, A) =>
      let X := T.X
      T := { T with X := {} }
      T := runP C l norm { T with X := { X with pending := X.pending.erase k } } A
  return T

/-! ## The walk's places and table -/

/-- a store of a byte of his position by its address outside the push and the clamp at the screen's edge (`PositionKeep.PosW` says that none runs from the
scroll handler's call on) -/
def posOut (sy : Syms) (m0 : Machine) (E : Env) (pc : UInt16) : Bool :=
  FrameKeep.storesTo (PositionWriters.posI sy) E.prg E.mask pc && !PositionWriters.innerP sy m0 pc

/-- what the walk's split asks of an instruction: not at a platform's entry (the field `SurfaceFrames.OnFrames.platNo`), and a store of a byte of his
position by its address only in the push or the clamp (the first half of `PositionKeep.PosW`, the field `SurfaceFrames.OnFrames.posW`) -/
def NoCut (sy : Syms) (m0 : Machine) (m : Machine) : Prop :=
  PlatformOff.PlatNo sy m ∧ (FrameKeep.storesTo (PositionWriters.posI sy) m.prg m.prgMask m.pc = true → PositionWriters.innerP sy m0 m.pc = true)

/-- **The walk's split**: that of `AreaInv`, and no state where `NoCut` fails -/
def spP (sy : Syms) (m0 : Machine) (P : CP) (E : Env) (A : AS) : List AS :=
  if PlatformOff.platAt sy A.pc || posOut sy m0 E A.pc then [] else AreaInv.spI sy m0 P E A

theorem cov_spP {m0 : Machine} {P : CP} {E : Env} {F : Nat × UInt8} (hb : ∀ d ∈ AreaInv.offs P, d < 2048) (hc : P.aol + 2 < 2048) :
    SideAcross.CovH E F (fun m => (AreaInv.MissA P m ∧ AreaInv.StairIn sy m0 m) ∧ NoCut sy m0 m) (spP sy m0 P E) := by
  intro A m hH hs
  have hpc : PlatformOff.platAt sy A.pc = false := by rw [← hs.pc]; exact PlatformOff.platAt_false hH.2.1
  have hpo : posOut sy m0 E A.pc = false := by
    unfold posOut
    have h2 := hH.2.2
    rw [hs.prg, hs.mask, hs.pc] at h2
    cases hst : FrameKeep.storesTo (PositionWriters.posI sy) E.prg E.mask A.pc
    · rfl
    · rw [h2 hst]; rfl
  unfold spP
  rw [hpc, hpo]
  exact AreaInv.cov_spI hb hc A m hH.1 hs

/-- **The walk's guard**: `AreaInv.guardI` with the injury timer protected (the walk keeps it known 0) -/
def guardP (sy : Syms) (m0 : Machine) (P : CP) (R : PR) : PipeWrites.Guard :=
  { AreaInv.guardI sy m0 P with prot := [R.jI] ++ (AreaInv.guardI sy m0 P).prot }

/-- the search's key: `AreaCastle.keyC`. States with the same key are joined, and the join keeps the claims that both have. (Round 48 measured keys with
the claims 1 and 4 in them: 1,125,199 keys and 7.8 GB, twice those of `keyC` (563,284), and the same ends: every end has claim 1, since the routine of the
relative position runs again after every push.) -/
def keyP (sy : Syms) (P : CP) (S : FrameKeep.Spot) (G : Guard) (A : AS) : Nat :=
  AreaCastle.keyC sy P S G A

/-- **The walk's places**, with no table -/
def baseP (sy : Syms) (m0 : Machine) (P : CP) : CfgP :=
  let E := PipeEntryRule.envOf m0
  let S := FrameKeep.spotOf sy m0
  let R := placesOf sy m0
  let G := guardP sy m0 P R
  { E, ops := (aRows E).toArray, S, G, t := #[], kl := #[], idx := {}, cut := ByteArray.mk (Array.replicate 65536 0), key := keyP sy P S G,
    sp := spP sy m0 P E, fb := AreaCastle.fbOf P, R }

/-- what the search keeps at its table points: `PrevKeep.normP` with the bytes taken back and the injury timer, and the claims (the places are computed
once, in `C`) -/
def normP (C : CfgP) (A : AS) : AS := { PrevKeep.normP C.S C.G (C.fb ++ [C.R.jI]) A with log := A.log }

/-- **The walk's table**, from the states at the scroll handler's call `starts` -/
def cfgP (sy : Syms) (m0 : Machine) (P : CP) (starts : List AS) : CfgP :=
  let C := baseP sy m0 P
  let q := FrameKeep.tableOfKW C.key (searchP C (FrameKeep.ctlI sy) (normP C) starts 1000000000).X
  { C with t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2 }

/-- the state where the walk starts: that of `AreaInv.startW`, with the injury timer known 0 and no claim -/
def startP (sy : Syms) (P : CP) (R : PR) (B : AS) : AS := { (AreaInv.startW sy P B).setK R.jI (AB.known 0) with log := [] }

/-- (no part of the proof) the search from the states at the scroll handler's call, and the table's check, with their measures -/
def expP (sy : Syms) (m0 : Machine) (v : UInt8) (cap : Nat) : String := Id.run do
  let P := AreaCastle.placesOf sy m0
  let R := placesOf sy m0
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let starts := P1.stops.toList.map (startP sy P R)
  let C0 := baseP sy m0 P
  let T := searchP C0 (FrameKeep.ctlI sy) (normP C0) starts cap
  let show1 := fun (h : Std.HashMap Nat Nat) => (h.toList.map fun (k, n) => s!"{k / 8}/{k % 8}:{n}")
  return s!"places x {R.xI} l {R.lI} r {R.rI} p {R.pI} j {R.jI}; starts {starts.length}; keys {T.X.done.size} pending {T.X.pending.size} steps {T.steps} ends {T.ends} " ++
    s!"endBad {T.endBad} endNo1 {T.endNo1}\n  endPcs {T.endPcs.toList}\n  fails {T.fails.toList}\n  made {show1 T.made}\n  lost {show1 T.lost}"

/-- (no part of the proof) the table's check -/
def expCheck (sy : Syms) (m0 : Machine) (v : UInt8) : Bool :=
  let P := AreaCastle.placesOf sy m0
  let R := placesOf sy m0
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C := cfgP sy m0 P (P1.stops.toList.map (startP sy P R))
  C.t.size > 0 && tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK && (P1.stops.toList.map (startP sy P R)).all (walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK)

/-! ## The check on the ROM, and one frame -/

/-- **The condition on each instruction from the scroll handler's call on** (asked by the field `SurfaceFrames.OnFrames.areaW`): a store through an index
or a pointer writes neither the injury timer nor a byte of `wlP` (his pixel, the left pixel, the place byte, the side collision's timer), and one that is
not `STA Rel,Y` (the routine of the relative position, which the walk follows) does not write `Rel` -/
def MissP (sy : Syms) (m0 : Machine) (m : Machine) : Prop := PushTimer.SideWL [(placesOf sy m0).jI] m ∧ WP (placesOf sy m0) m

/-- `MissP`, for a program -/
def missPB (sy : Syms) (m0 : Machine) (m : Machine) : Bool :=
  match PipeWrites.wTarget (PipeWrites.opAt m) m with
  | some t => !(decide (t < 0x2000) && ((placesOf sy m0).jI :: wlP (placesOf sy m0) ++ (if relStB (placesOf sy m0) m then [] else [(placesOf sy m0).rI])).contains
      (t &&& 0x7FF).toNat)
  | none => true

/-- round 48, for a program: run the frame of `M` with the input `i` and say whether from the first scroll handler's call after the player's routine on a store
through an index or a pointer writes a byte that `MissP` protects -/
def placeScan (sy : Syms) (m0 : Machine) (M : Machine) (i : UInt8) : Bool := Id.run do
  let t := M.frame + 1
  let mut c : Machine := { M with pad := smbToPad i }
  let mut n := 0
  let mut arr := false
  let mut atQ := false
  let mut missBad := false
  while n < fuelPerFrame && !(decide (c.frame ≥ t) || c.halted) do
    if !arr && c.pc == sy.PlayerCtrlRoutine then arr := true
    if arr && c.pc == sy.PlayerSubs then atQ := true
    if atQ && !missPB sy m0 c then missBad := true
    c := (PipeTransitionAll.go step c).2
    n := n + 1
  return missBad

/-- what `frame_place` says of a machine, for a program: the place byte is his pixel minus the screen's left pixel, or the side collision's timer is at
least 2 -/
def placeEndB (sy : Syms) (m0 : Machine) (m : Machine) : Bool :=
  m.ram.get! (placesOf sy m0).pI == m.ram.get! (placesOf sy m0).xI - m.ram.get! (placesOf sy m0).lI || decide (2 ≤ (m.ram.get! (placesOf sy m0).sI).toNat)

set_option maxRecDepth 100000 in
/-- `CleanK` of the walk's guard, from `CleanK` of `FrameKeep.guardE`, `SideAcross.MissB`, `AreaInv.MissA` and `MissP` -/
theorem cleanK_P {m0 : Machine} {P : CP} {q : UInt16} {m : Machine} (h : FrameKeep.CleanK (FrameKeep.guardE sy m0) q m) (hb : SideAcross.MissB sy m)
    (ha : AreaInv.MissA P m) (hl : MissP sy m0 m) : FrameKeep.CleanK (guardP sy m0 P (placesOf sy m0)) q m :=
  have hI := AreaInv.cleanK_I h hb ha
  ⟨fun t ht hq => SideAcross.plain_app (hI.store t ht hq) (hl.1 t ht), hI.read, hI.jump, hI.time⟩

theorem sim_startP {E : Env} {F : Nat × UInt8} {P : CP} {R : PR} {B : AS} {m : Machine} (hs : Sim E F (AreaInv.startW sy P B) m)
    (hj : m.ram.get! R.jI = 0) : Sim E F (startP sy P R B) m := by
  unfold startP
  refine EnemyKinds.simLog [] (PipeEntryRule.sim_setK' hs ?_)
  show m.ram.get! R.jI &&& 0xFF = 0 &&& 0xFF
  rw [hj]

/-- what the first walk asks at the scroll handler's call: the walk of this file succeeds -/
def atP (sy : Syms) (P : CP) (C : CfgP) (B : AS) : Bool := walkP C (FrameKeep.ctlI sy) FrameKeep.fuelK (startP sy P C.R B)

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then the walk of this file -/
def cfgPP (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : CP) (C : CfgP) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atP sy P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check on the ROM of the walk**: the walk of the pause bit up to the cut, from there the first walk of `AfterKeep` to the scroll handler's call, from
there the walk of this file to the frame's end -/
def checkP (sy : Syms) (m0 : Machine) (v : UInt8) (P : CP) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cfgP sy m0 P (P1.stops.toList.map (startP sy P (placesOf sy m0)))
  decide ((placesOf sy m0).rI < 2048) && decide ((placesOf sy m0).pI < 2048) && decide ((placesOf sy m0).sI < 2048) &&
    (AreaCastle.fbOf P).all (fun i => decide (i < 2048)) &&
    (AreaInv.bytes P).all (fun i => decide (i < 2048)) &&
    CtrlKeep.ctrlCheck1 (cfgPP sy m0 v q C1 P C) && C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atP sy P C) FrameKeep.fuelK) &&
    tableOKP C (FrameKeep.ctlI sy) FrameKeep.fuelK

section Frame
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {m0 : Machine}

/-- **A frame in control ends with the place byte equal to his pixel minus the screen's left pixel, or with the side collision's timer at least 2.** The
frame is as in `AreaInv.frame_inv` (start in the idle loop, `CleanK` of `guardE`, no store to the routine, the mode or the task, `FactsAt`, the jumpspring's
byte 0, `AreaInv.Inv`, `MissA` and `StairIn`); from the first scroll handler's call after the arrival `MissP` and `NoCut` hold at each instruction, and the
injury timer is 0 at that call. `hr`, `ha`, `hl` are the
checks on the ROM. -/
theorem frame_place {v : UInt8} {P : CP} (hr : AreaInv.check sy m0 v P = true) (ha : SideAcross.check sy m0 v = true) (hl : checkP sy m0 v P = true)
    {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hsp : peek m sy.JumpspringAnimCtrl = 0) (hI : AreaInv.Inv P m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hA : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → AreaInv.MissA P (trace m i n))
    (hM : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → MissP sy m0 (trace m i n))
    (hP : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → NoCut sy m0 (trace m i n))
    (hq : ∀ k, n₀ < k → (trace m i k).pc = sy.PlayerSubs → (∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) →
      (trace m i k).ram.get! (placesOf sy m0).jI = 0)
    (hS : ∀ n, (trace m i n).frame = m.frame → AreaInv.StairIn sy m0 (trace m i n)) :
    (frame m i).ram.get! (placesOf sy m0).pI = (frame m i).ram.get! (placesOf sy m0).xI - (frame m i).ram.get! (placesOf sy m0).lI ∨
      2 ≤ ((frame m i).ram.get! (placesOf sy m0).sI).toNat := by
  obtain ⟨_, hFc⟩ := AreaInv.check_parts hr
  obtain ⟨_, hka⟩ := SideAcross.check_parts ha
  simp only [checkP, Bool.and_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨hrI, hpI⟩, hsI⟩, hlf⟩, hlb⟩, hp1⟩, hp2⟩, hp3⟩ := hl
  have hrI' : (placesOf sy m0).rI < 2048 := of_decide_eq_true hrI
  have hpI' : (placesOf sy m0).pI < 2048 := of_decide_eq_true hpI
  have hsI' : (placesOf sy m0).sI < 2048 := of_decide_eq_true hsI
  have hfb := AreaCastle.fb_lt hlf
  have hbl : ∀ d ∈ AreaInv.bytes P, d < 2048 := by
    intro d hd
    have := List.all_eq_true.1 hlb d hd
    simpa using this
  have hob : ∀ d ∈ AreaInv.offs P, d < 2048 := fun d hd => hbl d (List.mem_append_right _ hd)
  have hcc : P.aol + 2 < 2048 := hfb _ (by simp [AreaCastle.fbOf])
  have hclF : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_E (hcl n)
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hclF n)
  have hx' : ∀ j, FrameKeep.storesTo (FrameKeep.ctlI sy) (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false := hx
  generalize CtrlKeep.cutTable sy m0 true = q at hp1 hp2 hp3
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp1 hp2 hp3
  generalize AfterKeep.q1Search sy m0 v cuts = P1 at hp1 hp2 hp3
  rcases CtrlKeep.cut_or_end2 (C := cfgPP sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P (cfgP sy m0 P (P1.stops.toList.map (startP sy P (placesOf sy m0)))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    have hw : walkQ1 (AfterKeep.q1Cfg sy m0 v P1) (FrameKeep.ctlI sy) sy.PlayerSubs (atP sy P (cfgP sy m0 P (P1.stops.toList.map (startP sy P (placesOf sy m0)))))
        FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) = true := hB2
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hw hsA a2 a5 hclF hx'
    -- the six bytes of `Inv` at the scroll handler's call are those of the frame's start
    have hspn : peek (trace m i k₀) sy.JumpspringAnimCtrl = 0 :=
      ((CtrlKeep.ctrl_keep hc h0 hclK a1 a2 a4).keep sy.JumpspringAnimCtrl (by simp [CtrlKeep.keepA])).trans hsp
    have e1 := AreaInv.keep_cutI hFc h0 hclK a1 a2 a4
    have e2 := AreaInv.keep_subsI hc hFc h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hIq : AreaInv.Inv P (trace m i kq) := AreaInv.inv_of_eq hI (fun d hd => (e2 d hd).trans (e1 d hd))
    -- the two bytes of `SideAcross.InvB` there
    have f1 := SideAcross.keep_cutA hka h0 hclK a1 a2 a4
    have f2 := SideAcross.keep_subsA hc hka h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hIB : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [f2 (SideAcross.bcpI sy) (by simp), f2 (SideAcross.sdoI sy) (by simp), f1 (SideAcross.bcpI sy) (by simp), f1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    -- the injury timer there
    have hsS := sim_startP (R := placesOf sy m0) (AreaInv.sim_setI (P := P) (SideAcross.sim_setB hsq hIB) hIq) (hq kq hkq hqq hbq)
    have hw1 : walkP (cfgP sy m0 P (P1.stops.toList.map (startP sy P (placesOf sy m0)))) (FrameKeep.ctlI sy) FrameKeep.fuelK
        (startP sy P (placesOf sy m0) Bq) = true := hatq
    have hJ := okP_all (C := cfgP sy m0 P (P1.stops.toList.map (startP sy P (placesOf sy m0))))
      (H := fun m => (AreaInv.MissA P m ∧ AreaInv.StairIn sy m0 m) ∧ NoCut sy m0 m)
      hrI' hpI' hsI' hfb (cov_spP (m0 := m0) hob hcc) hp3 rfl rfl hw1 hsS (J_nil _ _) hfq hdq
      (fun j hj hfj => cleanK_P (hcl j) (hF.2 j hfj) (hA kq j (Nat.le_of_lt hkq) hj hqq hfj) (hM kq j (Nat.le_of_lt hkq) hj hqq hfj))
      (fun j hj hfj => ⟨⟨hA kq j (Nat.le_of_lt hkq) hj hqq hfj, hS j hfj⟩, hP kq j (Nat.le_of_lt hkq) hj hqq hfj⟩)
      (fun j hj hfj => (hM kq j (Nat.le_of_lt hkq) hj hqq hfj).2) hx'
    rcases hJ with h1 | h4
    · exact Or.inl (h1.2.1 (by simp))
    · exact Or.inr (h4.2.2.2.2 (by simp))
  · exact absurd harr (hno n₀ hf0)

end Frame

end Smbrta.PlaceWalk
