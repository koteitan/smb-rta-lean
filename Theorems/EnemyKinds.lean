import Theorems.PlatformOff
import Theorems.AreaInv

/-!
# Above ground: a walk that follows the enemy slots' kinds (not used by the route)

The field `SurfaceFrames.OnFrames.platNo` (round 45) asks that from the scroll handler's call `Q` on no instruction is at the entry of a platform's routine
(`RunLargePlatform`, `RunSmallPlatform`). The enemies' routine enters them only through its dispatch on the kind of an enemy slot. Here a walk of TaintRun's
abstract machine from `Q` to the frame's end follows the slots' kinds by **marks**: a mark on a RAM byte says that the byte is in one of a list of classes of
known bits (`KOK`). The marks live in the state's `log`, which `Sim` does not read.

* A mark stays over a step that does not write its byte (`StepWrites.keepOK`), over `STA (zp),Y` whose target misses it (`SideRange.missP`), and over a store
  through a pointer at a place `up` where a condition on the instruction says that such a store writes no marked byte (`UpdW`, `stays`, `updC`, `updC_ok`).
* After a step a mark is made again on each byte whose abstract value has only bytes of its classes (`inC`, `inC_ok`); a byte with one class gets that class's
  bits (`fixC`, `fixC_ok`).
* Where an instruction reads a marked byte with more than one class, the walk splits the byte into a piece for each class (`splitC`, `cov_splitC`).
* The walk fails at a platform's entry (`bad`), and at the frame's end it asks every mark (`walkM`). A table state covers a state when it is less precise and
  its marks are marks of the state (`coverM`).

`okM_all`: from a state with its marks that covers the machine at `Q`, and with `CleanK`, the split's condition and `UpdW` at each instruction from `Q` on, no
instruction from `Q` on is at a platform's entry, and the frame ends with every mark. `frame_kinds` is one frame in control, as `AreaInv.frame_inv`, with the
walk on the base of `AreaInv` and the marked bytes kept from the frame's start to `Q` (`checkF`, `keep_cutK`, `keep_subsK`; a frame that does not come to
the player's routine keeps them, `keep_noCutK`).

**Not used by the route**: the check `check` of `frame_kinds` is not run. At the precision that the kinds need (each slot's kind exact at the dispatch, the
slot and `X` exact), the search of the walk's table did not end: on the base of `AreaInv` 524,000 keys after 1,500,000 paths (3.7 GB, 13 minutes); on the
base of `SideAcross` 423,000 keys after 1,500,000 paths (3.1 GB, 17 minutes). No explored path came to a platform's entry. The experiments `expY`, `expI` and
the program's command `enemy-walk` run the search. No game data. Page: `1-1/e-2-10-3-37-EnemyKinds.md`.
-/

namespace Smbrta.EnemyKinds

open TaintRun
open PipeWrites
open PipeTransitionAll (go)
open AfterKeep (walkQ1)

variable {sy : Syms}

/-! ## Marks: lists of classes of known bits

A mark on a RAM byte `i` says that the byte is in one of the classes `cOf M i` (a class is a pattern of known bits, `AB`). The marks of a state are in its
`log`, which `Sim` does not read. -/

/-- a byte is one that the pattern `c` allows, as a test -/
def memB (c : AB) (x : UInt8) : Bool := x &&& c.k == c.v &&& c.k

theorem memB_iff {c : AB} {x : UInt8} : memB c x = true ↔ c.mem x := by
  unfold memB AB.mem
  exact beq_iff_eq

/-- **The marks**: RAM bytes, each with its list of classes -/
abbrev MarksC := List (Nat × List AB)

/-- the classes of byte `i` -/
def cOf (M : MarksC) (i : Nat) : List AB := (M.lookup i).getD []

/-- the marked bytes -/
def dom (M : MarksC) : List Nat := M.map (·.1)

/-- the byte `x` is in a class of byte `i` -/
def inM (M : MarksC) (i : Nat) (x : UInt8) : Bool := (cOf M i).any fun c => memB c x

/-- **The marks hold** on a machine: each byte of `l` is in one of its classes -/
def KOK (M : MarksC) (l : List Nat) (m : Machine) : Prop := ∀ i ∈ l, inM M i (m.ram.get! i) = true

theorem kok_of_sub {M : MarksC} {l l' : List Nat} {m : Machine} (h : KOK M l m) (hs : ∀ i ∈ l', i ∈ l) : KOK M l' m := fun i hi => h i (hs i hi)

/-- every byte that `b` allows is in one of the classes of byte `i` -/
def inC (M : MarksC) (i : Nat) (b : AB) : Bool := (List.range 256).all fun n => !memB b n.toUInt8 || inM M i n.toUInt8

theorem inC_ok {M : MarksC} {i : Nat} {b : AB} {x : UInt8} (h : inC M i b = true) (hm : b.mem x) : inM M i x = true := by
  have h1 := List.all_eq_true.1 h x.toNat (List.mem_range.2 (UInt8.toNat_lt x))
  have e : x.toNat.toUInt8 = x := UInt8.ofNat_toNat
  rw [e] at h1
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h1
  rcases h1 with h1 | h1
  · rw [memB_iff.2 hm] at h1
    cases h1
  · exact h1

theorem simLog {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (l : List Nat) (h : Sim E F A m) : Sim E F { A with log := l } m := { h with }

/-! ## The marks over a step -/

/-- **A store through a pointer misses the bytes `l`**, where `PushTimer.SideWL` holds: `STA (zp),Y` writes only its target -/
theorem izy_wl {E : Env} {F : Nat × UInt8} {A : AS} {m : Machine} (hs : Sim E F A m) (hop : SideRange.opA E A = 0x91) (hn : A.nmi = false)
    (hp : 0x8000 ≤ A.pc) {l : List Nat} (hw : PushTimer.SideWL l m) {i : Nat} (hi : i ∈ l) : i ∉ StepWrites.stepLocs m := by
  intro hloc
  have hn' : m.nmiPending = false := by rw [hs.nmi]; exact hn
  have hp' : 0x8000 ≤ m.pc := by rw [hs.pc]; exact hp
  have hopm : m.prg.get! (m.pc &&& m.prgMask).toNat = 0x91 := by rw [hs.prg, hs.mask, hs.pc]; exact hop
  obtain ⟨c, a, hwd, hwt⟩ := PushTimer.w_md 0x91 (by decide) m
  unfold StepWrites.stepLocs at hloc
  rw [if_neg (by simp [hn']), if_neg (by simp [hs.halted]), PositionWriters.fetchP hp'] at hloc
  dsimp only at hloc
  rw [hopm, hwd] at hloc
  simp only [StepWrites.Wr.locs] at hloc
  have hop2 : PipeWrites.opAt m = 0x91 := hopm
  unfold StepWrites.ramIdx at hloc
  split at hloc
  · rename_i hlt
    simp only [List.mem_singleton] at hloc
    exact hw _ (by rw [hop2]; exact hwt) hlt (hloc ▸ hi)
  · simp at hloc

/-- the marked byte `i` stays over the step of `A₁`: the step does not write it (`StepWrites.keepOK`), or at `STA (zp),Y` its target misses it
(`SideRange.missP`), or the step is at a place of `up` (where a condition on the instruction says that a store through a pointer writes no marked byte) -/
def stays (E : Env) (up : UInt16 → Bool) (A₁ : AS) (i : Nat) : Bool :=
  StepWrites.keepOK E (fun j => j == i) A₁ ||
    (SideRange.opA E A₁ == 0x91 && !A₁.nmi && decide (0x8000 ≤ A₁.pc) && decide (0x8000 ≤ A₁.pc + 1) && (SideRange.missP i E A₁ || up A₁.pc))

/-- **The marks after a step** from `A₁` to `B`: those of `A₁` that stay, and each marked byte whose abstract value in `B` has only bytes of its classes -/
def updC (E : Env) (M : MarksC) (up : UInt16 → Bool) (A₁ B : AS) : List Nat :=
  (dom M).filter fun i => (A₁.log.contains i && stays E up A₁ i) || inC M i (B.getK i)

theorem updC_ok {E : Env} {F : Nat × UInt8} {M : MarksC} {up : UInt16 → Bool} {A₁ B : AS} {m : Machine}
    (hM : ∀ i ∈ dom M, i < 2048) (hs1 : Sim E F A₁ m) (hk : KOK M A₁.log m) (hB : Sim E F B (go step m).2)
    (hup : up A₁.pc = true → PushTimer.SideWL (dom M) m) : KOK M (updC E M up A₁ B) (go step m).2 := by
  intro i hi
  obtain ⟨hd, hc⟩ := List.mem_filter.1 hi
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨hl, hst⟩ | hc
  · have hl' : i ∈ A₁.log := List.contains_iff_mem.1 hl
    have e : (go step m).2.ram.get! i = m.ram.get! i := by
      unfold stays at hst
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hst
      rcases hst with h2 | ⟨⟨⟨⟨hop, hn⟩, hp⟩, hp1⟩, hm⟩
      · exact StepWrites.keep_step hs1 h2 i (beq_self_eq_true i)
      · rcases hm with hm | hm
        · exact StepWrites.step_ram m i (SideAcross.izy_locs hs1 hop hn hp hp1 hm)
        · exact StepWrites.step_ram m i (izy_wl hs1 hop hn hp (hup hm) hd)
    rw [e]
    exact hk i hl'
  · exact inC_ok hc (hB.ram i (hM i hd))

/-- **A marked byte with one class has that class's bits**, after each step: the state's bits of that byte are replaced by the class -/
def fixC (M : MarksC) (B : AS) : AS :=
  (dom M).foldl (fun B i => match cOf M i with
    | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
    | _ => B) B

theorem fixC_go {E : Env} {F : Nat × UInt8} {M : MarksC} {m : Machine} :
    ∀ (l : List Nat) (B : AS), Sim E F B m → KOK M B.log m →
      Sim E F (l.foldl (fun B i => match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B) B) m ∧
      (l.foldl (fun B i => match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B) B).log = B.log ∧
      (l.foldl (fun B i => match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B) B).k = B.k ∧
      (l.foldl (fun B i => match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B) B).pc = B.pc
  | [], _, hs, _ => ⟨hs, rfl, rfl, rfl⟩
  | i :: t, B, hs, hk => by
    simp only [List.foldl_cons]
    have step1 : Sim E F (match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B) m ∧ (match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B).log = B.log ∧ (match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B).k = B.k ∧ (match cOf M i with
        | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
        | _ => B).pc = B.pc := by
      split
      · rename_i c hcl
        split
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hm := hk i (List.contains_iff_mem.1 hc.1)
          unfold inM at hm
          rw [hcl] at hm
          simp only [List.any_cons, List.any_nil, Bool.or_false] at hm
          exact ⟨PipeEntryRule.sim_setK' hs (memB_iff.1 hm), rfl, rfl, rfl⟩
        · exact ⟨hs, rfl, rfl, rfl⟩
      · exact ⟨hs, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := step1
    obtain ⟨b1, b2, b3, b4⟩ := fixC_go t _ a1 (by rw [a2]; exact hk)
    exact ⟨b1, b2.trans a2, b3.trans a3, b4.trans a4⟩

theorem fixC_log_go (M : MarksC) : ∀ (l : List Nat) (B : AS), (l.foldl (fun B i => match cOf M i with
    | [c] => if B.log.contains i && decide (i < 2048) then B.setK i c else B
    | _ => B) B).log = B.log
  | [], _ => rfl
  | i :: t, B => by
    simp only [List.foldl_cons]
    rw [fixC_log_go M t]
    split
    · split <;> rfl
    · rfl

theorem fixC_log (M : MarksC) (B : AS) : (fixC M B).log = B.log := fixC_log_go M (dom M) B

theorem fixC_ok {E : Env} {F : Nat × UInt8} {M : MarksC} {B : AS} {m : Machine} (hs : Sim E F B m) (hk : KOK M B.log m) :
    Sim E F (fixC M B) m ∧ (fixC M B).log = B.log ∧ (fixC M B).k = B.k ∧ (fixC M B).pc = B.pc :=
  fixC_go (dom M) B hs hk

/-! ## The split of a marked byte -/

/-- the RAM index an instruction reads, when its address is known: no part of the proof (it says only where the walk splits) -/
def rdIdx (E : Env) (A : AS) : Option Nat :=
  if A.nmi || decide (A.pc < 0x8000) then none else
  let op := E.prg.get! (A.pc &&& E.mask).toNat
  let b1 := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
  let b2 := E.prg.get! ((A.pc + 2) &&& E.mask).toNat
  let ab : UInt16 := b1.toUInt16 ||| (b2.toUInt16 <<< 8)
  let ram := fun (a : UInt16) => if a < 0x2000 then some (a &&& 0x7FF).toNat else none
  let zp := [0xA5, 0xA6, 0xA4, 0xC5, 0xE4, 0xC4, 0x65, 0xE5, 0x25, 0x05, 0x45, 0x24, 0xE6, 0xC6, 0x06, 0x46, 0x26, 0x66]
  let zpx := [0xB5, 0xB4, 0xD5, 0x75, 0xF5, 0x35, 0x15, 0x55, 0xF6, 0xD6, 0x16, 0x56, 0x36, 0x76]
  let ab0 := [0xAD, 0xAE, 0xAC, 0xCD, 0xEC, 0xCC, 0x6D, 0xED, 0x2D, 0x0D, 0x4D, 0x2C, 0xEE, 0xCE, 0x0E, 0x4E, 0x2E, 0x6E]
  let abx := [0xBD, 0xBC, 0xDD, 0x7D, 0xFD, 0x3D, 0x1D, 0x5D, 0xFE, 0xDE, 0x1E, 0x5E, 0x3E, 0x7E]
  let aby := [0xB9, 0xBE, 0xD9, 0x79, 0xF9, 0x39, 0x19, 0x59]
  if zp.contains op.toNat then some b1.toNat
  else if zpx.contains op.toNat then (if A.x.isK then some (b1 + A.x.v).toNat else none)
  else if op == 0xB6 then (if A.y.isK then some (b1 + A.y.v).toNat else none)
  else if ab0.contains op.toNat then ram ab
  else if abx.contains op.toNat then (if A.x.isK then ram (ab + A.x.v.toUInt16) else none)
  else if aby.contains op.toNat then (if A.y.isK then ram (ab + A.y.v.toUInt16) else none)
  else none

/-- the bytes of the pointer that `(zp),Y` reads: no part of the proof -/
def ptrIdx (E : Env) (A : AS) : List Nat :=
  if A.nmi || decide (A.pc < 0x8000) then [] else
  let op := E.prg.get! (A.pc &&& E.mask).toNat
  let b1 := E.prg.get! ((A.pc + 1) &&& E.mask).toNat
  if [0xB1, 0x91, 0xD1, 0x71, 0xF1, 0x31, 0x11, 0x51].contains op.toNat then [b1.toNat, (b1 + 1).toNat] else []

/-- **The split of a marked byte `i`** that the state does not know, and that has more than one class: a piece for each class -/
def splitAtC (M : MarksC) (i : Nat) (A : AS) : List AS :=
  if A.log.contains i && !(A.getK i).isK && decide (1 < (cOf M i).length) && decide (i < 2048) then (cOf M i).map fun c => A.setK i c else [A]

theorem cov_splitAtC {E : Env} {F : Nat × UInt8} {M : MarksC} {i : Nat} {A : AS} {m : Machine} (hs : Sim E F A m) (hk : KOK M A.log m) :
    ∃ B ∈ splitAtC M i A, Sim E F B m ∧ B.k = A.k ∧ B.log = A.log := by
  unfold splitAtC
  split
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hm := hk i (List.contains_iff_mem.1 hc.1.1.1)
    unfold inM at hm
    obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.1 hm
    exact ⟨A.setK i c, List.mem_map.2 ⟨c, hc1, rfl⟩, PipeEntryRule.sim_setK' hs (memB_iff.1 hc2), rfl, rfl⟩
  · exact ⟨A, List.mem_singleton_self _, hs, rfl, rfl⟩

theorem cov_splitAtC_list {E : Env} {F : Nat × UInt8} {M : MarksC} {m : Machine} {A0 : AS} :
    ∀ (is : List Nat) (L : List AS), (∃ B ∈ L, Sim E F B m ∧ B.k = A0.k ∧ B.log = A0.log) → KOK M A0.log m →
      ∃ B ∈ is.foldl (fun l i => l.flatMap (splitAtC M i)) L, Sim E F B m ∧ B.k = A0.k ∧ B.log = A0.log
  | [], _, h, _ => h
  | i :: t, L, ⟨B, hB, h1, h2, h3⟩, hk => by
    simp only [List.foldl_cons]
    obtain ⟨C, hC, c1, c2, c3⟩ := cov_splitAtC (i := i) h1 (by rw [h3]; exact hk)
    exact cov_splitAtC_list t _ ⟨C, List.mem_flatMap.2 ⟨B, hB, hC⟩, c1, c2.trans h2, c3.trans h3⟩ hk

/-- **The splits of a step**: the bytes of a pointer that the instruction reads, then the byte that it reads -/
def splitC (E : Env) (M : MarksC) (A : AS) : List AS :=
  ((ptrIdx E A).foldl (fun l i => l.flatMap (splitAtC M i)) [A]).flatMap fun B => match rdIdx E B with
    | some i => splitAtC M i B
    | none => [B]

theorem cov_splitC {E : Env} {F : Nat × UInt8} {M : MarksC} {A : AS} {m : Machine} (hs : Sim E F A m) (hk : KOK M A.log m) :
    ∃ B ∈ splitC E M A, Sim E F B m ∧ B.k = A.k ∧ B.log = A.log := by
  obtain ⟨B, hB, h1, h2, h3⟩ := cov_splitAtC_list (A0 := A) (ptrIdx E A) [A] ⟨A, List.mem_singleton_self _, hs, rfl, rfl⟩ hk
  unfold splitC
  cases hr : rdIdx E B with
  | none => exact ⟨B, List.mem_flatMap.2 ⟨B, hB, by rw [hr]; exact List.mem_singleton_self _⟩, h1, h2, h3⟩
  | some i =>
    obtain ⟨C, hC, c1, c2, c3⟩ := cov_splitAtC (i := i) h1 (by rw [h3]; exact hk)
    exact ⟨C, List.mem_flatMap.2 ⟨B, hB, by rw [hr]; exact hC⟩, c1, c2.trans h2, c3.trans h3⟩
/-! ## The walk with marks -/

/-- **The walk's table**, with its split `sp` (before the marks' split), the marks `M`, the bytes `fb` that it takes back after a store through an index or a
pointer (`SideAcross.fixP`), the places `up` of `stays`, and the places `bad` where it fails (the platforms' routines) -/
structure CfgM where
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
  M : MarksC
  fb : List Nat
  up : UInt16 → Bool
  bad : UInt16 → Bool

/-- the pieces of a step: `FrameKeep.preK`, the split `sp` (each piece with the marks of `A`), then the marks' split -/
def piecesM (C : CfgM) (A : AS) : List AS :=
  (((FrameKeep.preK C.S C.G A).flatMap C.sp).map fun B => { B with log := A.log }).flatMap (splitC C.E C.M)

/-- the state after the step of the piece `A₁` to `B0`: `SideAcross.fixP`, the marks after the step, and the marks with one class -/
def nextM (C : CfgM) (A₁ B0 : AS) : AS :=
  fixC C.M { SideAcross.fixP C.E C.fb A₁ B0 with log := updC C.E C.M C.up A₁ (SideAcross.fixP C.E C.fb A₁ B0) }

/-- `B` is covered by a state of the table: its known bits, and the table state's marks are marks of `B` -/
def coverM (C : CfgM) (B : AS) : Bool :=
  (C.idx.getD (C.key B) []).any fun i =>
    match C.t[i]?, C.kl[i]? with
    | some D, some l => PipeWrites.leK B D l && D.log.all B.log.contains
    | _, _ => false

/-- **The walk**: from `A`, step by step, until each path stops at a store to a byte of `l` by its address, comes to a state of the table, or ends the frame
with every byte marked; no state is at a place of `bad` -/
def walkM (C : CfgM) (l : List Nat) : Nat → AS → Bool
  | 0, _ => false
  | n + 1, A => FrameKeep.storesTo l C.E.prg C.E.mask A.pc || (!C.bad A.pc && (piecesM C A).all fun A₁ =>
    !isRkDec C.E A₁.pc (LagFrames.opOf C.E A₁) && (FrameKeep.kstep C.S C.G C.E C.ops A₁).all fun r =>
    match r with
    | none => false
    | some B0 =>
      if (nextM C A₁ B0).k == A.k then (C.cut.get! (nextM C A₁ B0).pc.toNat != 0 && coverM C (nextM C A₁ B0)) || walkM C l n (nextM C A₁ B0)
      else (dom C.M).all (nextM C A₁ B0).log.contains)

/-- the table's check: from each state of the table, the walk succeeds -/
def tableOKM (C : CfgM) (l : List Nat) (Fu : Nat) : Bool := C.t.all (walkM C l Fu)

section
open PipeEntryRule (trace)
open PipeTransition (frame)

variable {C : CfgM} {l : List Nat} {Fu : Nat} {F : Nat × UInt8}

/-- `A` covers `m` with its marks, and a walk from `A` succeeds -/
def LiveM (C : CfgM) (l : List Nat) (F : Nat × UInt8) (A : AS) (m : Machine) : Prop :=
  Sim C.E F A m ∧ KOK C.M A.log m ∧ ∃ n, walkM C l n A = true

theorem cover_liveM (ht : tableOKM C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) {B : AS} {m : Machine} (hs : Sim C.E F B m)
    (hk : KOK C.M B.log m) (h : coverM C B = true) : ∃ D, LiveM C l F D m ∧ D.k = B.k := by
  unfold coverM at h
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
    have hkD : KOK C.M D.log m := fun j hj => hk j (List.contains_iff_mem.1 (List.all_eq_true.1 h2.2 j hj))
    have hall := (Array.all_eq_true.1 ht) i hi
    rw [he] at hall
    exact ⟨D, ⟨sim_le hle hs, hkD, Fu, hall⟩, (PipeWrites.le_k hle).symm⟩
  · cases h2

theorem cov_piecesM {H : Machine → Prop} (hsp : SideAcross.CovH C.E F H C.sp) {A : AS} {m : Machine} (hc : FrameKeep.CleanK C.G C.S.store m) (hH : H m)
    (hs : Sim C.E F A m) (hk : KOK C.M A.log m) : ∃ A₁ ∈ piecesM C A, Sim C.E F A₁ m ∧ A₁.k = A.k ∧ A₁.log = A.log := by
  obtain ⟨A₀, hA0, hs0, hk0⟩ := FrameKeep.cov_preK hc hs
  obtain ⟨A₂, hA2, hs2, hk2⟩ := hsp A₀ m hH hs0
  have hs3 : Sim C.E F { A₂ with log := A.log } m := { hs2 with }
  obtain ⟨A₁, hA1, hs1, hk1, hl1⟩ := cov_splitC (M := C.M) hs3 hk
  refine ⟨A₁, List.mem_flatMap.2 ⟨{ A₂ with log := A.log }, List.mem_map.2 ⟨A₂, List.mem_flatMap.2 ⟨A₀, hA0, hA2⟩, rfl⟩, hA1⟩, hs1, ?_, hl1⟩
  rw [hk1]
  exact hk2.trans hk0

theorem nextM_ok {A₁ B0 : AS} {m : Machine} (hM : ∀ i ∈ dom C.M, i < 2048) (hfb : ∀ i ∈ C.fb, i < 2048) (hs1 : Sim C.E F A₁ m)
    (hk1 : KOK C.M A₁.log m) (hB : Sim C.E F B0 (go step m).2) (hup : C.up A₁.pc = true → PushTimer.SideWL (dom C.M) m) :
    Sim C.E F (nextM C A₁ B0) (go step m).2 ∧ KOK C.M (nextM C A₁ B0).log (go step m).2 ∧ (nextM C A₁ B0).k = B0.k := by
  have hB1 := SideAcross.fixP_sim hfb hs1 hB
  have hB2 : Sim C.E F { SideAcross.fixP C.E C.fb A₁ B0 with log := updC C.E C.M C.up A₁ (SideAcross.fixP C.E C.fb A₁ B0) } (go step m).2 := { hB1 with }
  have hK2 := updC_ok (up := C.up) hM hs1 hk1 hB1 hup
  obtain ⟨f1, f2, f3, _⟩ := fixC_ok (M := C.M) hB2 hK2
  refine ⟨f1, ?_, ?_⟩
  · unfold nextM
    rw [f2]
    exact hK2
  · unfold nextM
    rw [f3]
    exact SideAcross.fixP_k _ _ _ _

/-- **One step of the walk**: the state is at no place of `bad`, and the next machine is covered by a live state in the same frame, or it starts the next
frame with every byte marked -/
theorem live_stepM {H : Machine → Prop} (hM : ∀ i ∈ dom C.M, i < 2048) (hfb : ∀ i ∈ C.fb, i < 2048) (hsp : SideAcross.CovH C.E F H C.sp)
    (ht : tableOKM C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray) {A : AS} {m : Machine}
    (hl : LiveM C l F A m) (hh : FrameKeep.CleanK C.G C.S.store m) (hH : H m) (hx : FrameKeep.storesTo l m.prg m.prgMask m.pc = false)
    (hup : C.up m.pc = true → PushTimer.SideWL (dom C.M) m) :
    C.bad m.pc = false ∧
    ((∃ A', LiveM C l F A' (go step m).2 ∧ A'.k = A.k ∧ (go step m).2.frame = m.frame ∧ m.fdot + 3 ≤ (go step m).2.fdot) ∨
      ((go step m).2.frame = m.frame + 1 ∧ KOK C.M (dom C.M) (go step m).2)) := by
  obtain ⟨hs, hk, n, hw0⟩ := hl
  cases n with
  | zero => simp [walkM] at hw0
  | succ n =>
    have hx' : FrameKeep.storesTo l C.E.prg C.E.mask A.pc = false := by rw [← hs.prg, ← hs.mask, ← hs.pc]; exact hx
    simp only [walkM, hx', Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at hw0
    obtain ⟨hbad, hw1⟩ := hw0
    refine ⟨by rw [hs.pc]; exact hbad, ?_⟩
    obtain ⟨A₁, hA, hs1, hk1, hl1⟩ := cov_piecesM hsp hh hH hs hk
    have hk1' : KOK C.M A₁.log m := by rw [hl1]; exact hk
    simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hw1
    obtain ⟨hd, hw2⟩ := hw1 A₁ hA
    obtain ⟨r, hr, hB⟩ := AfterKeep.s_kstepL hops hd hh hs1
    have hw3 := hw2 r hr
    cases r with
    | none => simp at hw3
    | some B =>
      obtain ⟨h1, h2⟩ := hB B rfl
      have hup' : C.up A₁.pc = true → PushTimer.SideWL (dom C.M) m := by rw [← hs1.pc]; exact hup
      obtain ⟨n1, n2, n3⟩ := nextM_ok (C := C) hM hfb hs1 hk1' h1 hup'
      dsimp only at hw3
      rcases h2 with ⟨k1, k2, k3⟩ | ⟨k1, k2⟩
      · left
        have e : (nextM C A₁ B).k = A.k := by rw [n3, k1, hk1]
        rw [if_pos (by simp [e])] at hw3
        simp only [Bool.or_eq_true, Bool.and_eq_true] at hw3
        rcases hw3 with ⟨_, h3⟩ | h3
        · obtain ⟨D, hD, hkD⟩ := cover_liveM ht hkl n1 n2 h3
          exact ⟨D, hD, by rw [hkD, e], k2, k3⟩
        · exact ⟨_, ⟨n1, n2, n, h3⟩, e, k2, k3⟩
      · right
        have e : (nextM C A₁ B).k ≠ A.k := by rw [n3, k1, hk1]; omega
        rw [if_neg (by simp [e])] at hw3
        refine ⟨k2, fun j hj => n2 j (List.contains_iff_mem.1 (List.all_eq_true.1 hw3 j hj))⟩

/-- **The walk from `k` to the frame's end**: no instruction of the frame from `k` on is at a place of `bad`, and the machine at the frame's end has every
byte marked. `CleanK` of the walk's guard, the split's condition `H` and the condition at the places `up` are asked of each instruction from `k` on, in the
frame. -/
theorem okM_all {H : Machine → Prop} (hM : ∀ i ∈ dom C.M, i < 2048) (hfb : ∀ i ∈ C.fb, i < 2048) (hsp : SideAcross.CovH C.E F H C.sp)
    (ht : tableOKM C l Fu = true) (hkl : C.kl = C.t.map PipeWrites.knownOf) (hops : C.ops = (aRows C.E).toArray)
    {m : Machine} {i : UInt8} {k Fu' : Nat} {A : AS} (hw : walkM C l Fu' A = true) (hs : Sim C.E F A (trace m i k)) (hk : KOK C.M A.log (trace m i k))
    (hf : (trace m i k).frame = m.frame) (hd : m.fdot + 3 * k ≤ (trace m i k).fdot)
    (hcl : ∀ j, k ≤ j → (trace m i j).frame = m.frame → FrameKeep.CleanK C.G C.S.store (trace m i j))
    (hH : ∀ j, k ≤ j → (trace m i j).frame = m.frame → H (trace m i j))
    (hup : ∀ j, k ≤ j → (trace m i j).frame = m.frame → C.up (trace m i j).pc = true → PushTimer.SideWL (dom C.M) (trace m i j))
    (hx : ∀ j, FrameKeep.storesTo l (trace m i j).prg (trace m i j).prgMask (trace m i j).pc = false) :
    (∀ j, k ≤ j → (trace m i j).frame = m.frame → C.bad (trace m i j).pc = false) ∧ KOK C.M (dom C.M) (frame m i) := by
  have key : ∀ d, (∃ A, LiveM C l F A (trace m i (k + d)) ∧ (trace m i (k + d)).frame = m.frame ∧ m.fdot + 3 * (k + d) ≤ (trace m i (k + d)).fdot) ∨
      ((trace m i (k + d)).frame = m.frame + 1 ∧ KOK C.M (dom C.M) (trace m i (k + d))) := by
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
        rcases (live_stepM hM hfb hsp ht hkl hops h1 (hcl (k + d) (by omega) h2) (hH (k + d) (by omega) h2) (hx (k + d))
          (hup (k + d) (by omega) h2)).2 with ⟨A', a1, _, a3, a4⟩ | ⟨a1, a2⟩
        · exact Or.inl ⟨A', a1, by rw [a3, h2], by omega⟩
        · exact Or.inr ⟨by rw [a1, h2], a2⟩
      · have hst : ((trace m i (k + d)).frame ≥ m.frame + 1 || (trace m i (k + d)).halted) = true := by simp [h1]
        rw [show k + (d + 1) = k + d + 1 by omega, PipeEntryRule.trace_stop hst 1]
        exact Or.inr ⟨h1, h4⟩
  refine ⟨fun j hj hfj => ?_, ?_⟩
  · rcases key (j - k) with ⟨A, h1, h2, _⟩ | ⟨h1, _⟩
    · rw [show k + (j - k) = j by omega] at h1 h2
      exact (live_stepM hM hfb hsp ht hkl hops h1 (hcl j hj hfj) (hH j hj hfj) (hx j) (hup j hj hfj)).1
    · rw [show k + (j - k) = j by omega] at h1
      omega
  · have hk' : k < fuelPerFrame := by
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
/-! ## The places, the marks and the walk's table -/

/-- the platforms' routines: the walk fails at their entries -/
def platBad (sy : Syms) (pc : UInt16) : Bool := PlatformOff.platAt sy pc

/-- **The two stores through a pointer into the block buffers after the scroll handler's call**: the updater's (`PoleUpd`'s place, the first `STA (zp),Y`
of `BlockObjMT_Updater`) and that of `ErACM` (the coin's erase) -/
def updSt (sy : Syms) (m0 : Machine) : UInt16 := PipeEntryRule.findOp m0 sy.BlockObjMT_Updater 0x91 64
def eraSt (sy : Syms) (m0 : Machine) : UInt16 := PipeEntryRule.findOp m0 sy.ErACM 0x91 16

/-- the places of `stays`: the two stores -/
def upAt (sy : Syms) (m0 : Machine) (pc : UInt16) : Bool := pc == updSt sy m0 || pc == eraSt sy m0

/-- the search's state: the table being made, and what it counts (no part of the proof) -/
structure SK where
  X : SG := {}
  bad : Std.HashMap Nat Nat := {}
  fails : Std.HashMap Nat Nat := {}
  ends : Nat := 0
  endBad : Nat := 0
  steps : Nat := 0
  /-- the first places where a path loses a mark (pc * 4096 + byte), and the values stored there when known (byte * 256 + value) -/
  first : Std.HashMap Nat Nat := {}
  stored : Std.HashMap Nat Nat := {}

/-- the search's step into the table: a state as the search keeps it (`PrevKeep.normP` with the bytes `keep`, and its marks); joins keep the marks of both -/
def routeK (norm : AS → AS) (key : AS → Nat) (X : SG) (B0 : AS) : SG :=
  let B := norm B0
  let K := key B
  match X.done[K]? with
  | some (D, l0) =>
    let l := l0.getD (knownOf D)
    if leK B D l && D.log.all B.log.contains then { X with multi := X.multi.insert K (), done := X.done.insert K (D, some l) } else
    let J := { joinK D B l with log := D.log.filter B.log.contains }
    let l' := l.filter fun i => J.kn.get! i != 0
    { X with pending := X.pending.insert K J, done := X.done.insert K (J, some l'), multi := X.multi.insert K () }
  | none => { X with pending := X.pending.insert K B, done := X.done.insert K (B, none) }

/-- one path of the search, with the steps of `walkM` (no part of the proof) -/
def runK (C : CfgM) (l : List Nat) (norm : AS → AS) (T0 : SK) (A0 : AS) : SK := Id.run do
  let mut T := T0
  let mut cur := A0
  let mut run := 0
  while true do
    if FrameKeep.storesTo l C.E.prg C.E.mask cur.pc then break
    if C.bad cur.pc then
      T := { T with bad := T.bad.insert cur.pc.toNat (T.bad.getD cur.pc.toNat 0 + 1) }
      break
    let mut good : List AS := []
    for A1 in piecesM C cur do
      if isRkDec C.E A1.pc (LagFrames.opOf C.E A1) then
        T := { T with fails := T.fails.insert A1.pc.toNat (T.fails.getD A1.pc.toNat 0 + 1) }
      for r in FrameKeep.kstep C.S C.G C.E C.ops A1 do
        T := { T with steps := T.steps + 1 }
        match r with
        | none => T := { T with fails := T.fails.insert A1.pc.toNat (T.fails.getD A1.pc.toNat 0 + 1) }
        | some B0 =>
          let B := nextM C A1 B0
          if (dom C.M).all A1.log.contains then
            for i in dom C.M do
              if !B.log.contains i then
                T := { T with first := T.first.insert (A1.pc.toNat * 4096 + i) (T.first.getD (A1.pc.toNat * 4096 + i) 0 + 1) }
                if (B.getK i).isK then T := { T with stored := T.stored.insert (i * 256 + (B.getK i).v.toNat) 0 }
          if B.k != cur.k then
            T := { T with ends := T.ends + 1 }
            if !(dom C.M).all B.log.contains then T := { T with endBad := T.endBad + 1 }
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
      T := { T with X := routeK norm C.key { T.X with leaders := T.X.leaders.insert b.pc.toNat () } b }
    break
  return T

/-- the search from `starts`, with at most `cap` pending states taken (no part of the proof) -/
def searchK (C : CfgM) (l : List Nat) (norm : AS → AS) (starts : List AS) (cap : Nat) : SK := Id.run do
  let mut T : SK := { X := starts.foldl (routeK norm C.key) {} }
  let mut n := 0
  while n < cap do
    n := n + 1
    match T.X.pending.minEntry? with
    | none => break
    | some (k, A) => T := runK C l norm { T with X := { T.X with pending := T.X.pending.erase k } } A
  return T
/-! ## The checks on the ROM -/

/-- **The condition on two instructions** (the field `OnFrames.updW`): at the two stores through a pointer into the block buffers after the scroll handler's
call (`upAt`), no store through an index or a pointer writes a marked byte -/
def UpdW (sy : Syms) (m0 : Machine) (M : MarksC) (m : Machine) : Prop := upAt sy m0 m.pc = true → PushTimer.SideWL (dom M) m

/-- the search's key (no part of the proof): `AreaCastle.keyC`, `X`, `Y`, the slot (`ObjectOffset`), the marked bytes with one class and the marks -/
def keyM (sy : Syms) (P : AreaCastle.CP) (S : FrameKeep.Spot) (G : Guard) (M : MarksC) (A : AS) : Nat :=
  let num := fun (b : AB) => b.k.toNat * 256 + (b.v &&& b.k).toNat
  let n := AreaCastle.keyC sy P S G A
  let n := ((n * 65536 + num A.x) * 65536 + num A.y) * 65536 + num (A.getK P.oo)
  let n := ((M.filter fun p => p.2.length == 1).map (·.1)).foldl (fun n i => n * 65536 + num (A.getK i)) n
  M.foldl (fun n p => n * 2 + (if A.log.contains p.1 then 1 else 0)) n

/-- **The walk's places**, with no table: the walk of `AreaInv` (its guard, its split, its bytes taken back) with the marks `M`, the places `upAt` and the
platforms' entries as `bad` -/
def baseM (sy : Syms) (m0 : Machine) (P : AreaCastle.CP) (M : MarksC) : CfgM :=
  let E := PipeEntryRule.envOf m0
  let S := FrameKeep.spotOf sy m0
  let G := AreaInv.guardI sy m0 P
  { E, ops := (aRows E).toArray, S, G, t := #[], kl := #[], idx := {}, cut := ByteArray.mk (Array.replicate 65536 0), key := keyM sy P S G M,
    sp := AreaInv.spI sy m0 P E, M, fb := AreaCastle.fbOf P, up := upAt sy m0, bad := platBad sy }

/-- what the search keeps at its table points (no part of the proof): `PrevKeep.normP` with the bytes taken back, the slot and the marked bytes with one
class, and the marks -/
def normM (sy : Syms) (m0 : Machine) (P : AreaCastle.CP) (M : MarksC) (A : AS) : AS :=
  { PrevKeep.normP (FrameKeep.spotOf sy m0) (AreaInv.guardI sy m0 P) (AreaCastle.fbOf P ++ P.oo :: (M.filter fun p => p.2.length == 1).map (·.1)) A with log := A.log }

/-- **The walk's table**, from the states at the scroll handler's call `starts` (the search is no part of the proof) -/
def cfgM (sy : Syms) (m0 : Machine) (P : AreaCastle.CP) (M : MarksC) (starts : List AS) : CfgM :=
  let C := baseM sy m0 P M
  let q := FrameKeep.tableOfKW C.key (searchK C (FrameKeep.ctlI sy) (normM sy m0 P M) starts 1000000000).X
  { C with t := q.1, kl := q.1.map knownOf, idx := q.2.1, cut := q.2.2 }

/-- the state where the walk starts, from a state of the first walk at the scroll handler's call: the two bytes of `SideAcross.InvB`, the facts of
`AreaInv.Inv`, every byte marked, and the marks with one class -/
def startM (sy : Syms) (P : AreaCastle.CP) (M : MarksC) (B : AS) : AS := fixC M { AreaInv.startW sy P B with log := dom M }

/-- what the first walk asks at the scroll handler's call: the walk of this file succeeds -/
theorem startM_log (sy : Syms) (P : AreaCastle.CP) (M : MarksC) (B : AS) : (startM sy P M B).log = dom M := by
  unfold startM
  rw [fixC_log]

def atM (sy : Syms) (P : AreaCastle.CP) (C : CfgM) (B : AS) : Bool := walkM C (FrameKeep.ctlI sy) FrameKeep.fuelK (startM sy P C.M B)

/-- the walk of the pause bit up to the cut, then the first walk to the scroll handler's call, then the walk of this file -/
def cfgPM (sy : Syms) (m0 : Machine) (v : UInt8) (q : CtrlKeep.Table) (C1 : FrameKeep.CfgK) (P : AreaCastle.CP) (C : CfgM) : CtrlKeep.CfgR :=
  { CtrlKeep.cfgPz sy m0 q with
    after := fun B => walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atM sy P C) FrameKeep.fuelK (CtrlKeep.toA (CtrlKeep.watchA sy m0 v) (CtrlKeep.valA sy v) B) }

/-- **The check on the ROM of the walk**: the walk of the pause bit up to the cut, from there the first walk of `AfterKeep` to the scroll handler's call, from
there the walk of this file to the frame's end -/
def checkW (sy : Syms) (m0 : Machine) (v : UInt8) (P : AreaCastle.CP) (M : MarksC) : Bool :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C1 := AfterKeep.q1Cfg sy m0 v P1
  let C := cfgM sy m0 P M (P1.stops.toList.map (startM sy P M))
  (AreaCastle.fbOf P).all (fun i => decide (i < 2048)) && (dom M).all (fun i => decide (i < 2048)) && CtrlKeep.ctrlCheck1 (cfgPM sy m0 v q C1 P C) &&
    C1.t.all (walkQ1 C1 (FrameKeep.ctlI sy) sy.PlayerSubs (atM sy P C) FrameKeep.fuelK) && tableOKM C (FrameKeep.ctlI sy) FrameKeep.fuelK

/-- **The check on the ROM of the marked bytes from the frame's start to the scroll handler's call** (as `AreaInv.checkF`): for each, the walk of
`CtrlKeep` up to the player's routine or to the end of a frame that does not come there, and from there the walk of `PlaceKeep` to the scroll handler with the
jumpspring's byte known 0 -/
def checkF (sy : Syms) (m0 : Machine) (v : UInt8) (bs : List Nat) : Bool :=
  let q0 := CtrlKeep.cutTable sy m0 false
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  sy.PlayerCtrlRoutine != sy.PlayerSubs && bs.all (fun b => CtrlKeep.ctrlCheck1 (CtrlKeep.cfgOf sy m0 q0 b false)) &&
  bs.all (fun b => CtrlKeep.ctrlCheck1 (AreaInv.cfgPbS sy m0 v q (AreaInv.pbCfgS sy m0 v b cuts)) &&
    (AreaInv.pbCfgS sy m0 v b cuts).t.all (PlaceKeep.walkQP (AreaInv.pbCfgS sy m0 v b cuts) (FrameKeep.ctlI sy) sy.PlayerSubs EdgeStep.atRk FrameKeep.fuelK))

/-- **The checks on the ROM of this file** -/
def check (sy : Syms) (m0 : Machine) (v : UInt8) (P : AreaCastle.CP) (M : MarksC) : Bool := checkW sy m0 v P M && checkF sy m0 v (dom M)

theorem check_parts {m0 : Machine} {v : UInt8} {P : AreaCastle.CP} {M : MarksC} (h : check sy m0 v P M = true) :
    checkW sy m0 v P M = true ∧ checkF sy m0 v (dom M) = true := by
  simpa only [check, Bool.and_eq_true] using h

/-! ## On the ROM: one frame -/

section Frame
open PipeEntryRule (trace)
open PipeTransition (frame)
open AfterKeep (walkQ1)

variable {m0 : Machine}

/-- **The marked bytes at the player's routine** are those of the frame's start (as `AreaInv.keep_cutI`) -/
theorem keep_cutK {v : UInt8} {bs : List Nat} (hc : checkF sy m0 v bs = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n)) {k : Nat}
    (hk : (trace m i k).pc = sy.PlayerCtrlRoutine) (hf : (trace m i k).frame = m.frame)
    (hfirst : ∀ j, j < k → (trace m i j).pc ≠ sy.PlayerCtrlRoutine) : ∀ x ∈ bs, (trace m i k).ram.get! x = m.ram.get! x := by
  intro b hb
  simp only [checkF, Bool.and_eq_true, List.all_eq_true] at hc
  have hb1 := hc.1.2 b hb
  obtain ⟨B, hB, hs⟩ := CtrlKeep.at_cut (C := CtrlKeep.cfgOf sy m0 (CtrlKeep.cutTable sy m0 false) b false) hb1 rfl rfl rfl
    (CtrlKeep.cfg_start _ _ false h0) hcl hk hf hfirst
  simp only [CtrlKeep.atCut, Bool.and_eq_true, Bool.not_eq_true'] at hB
  have h1 := hs.rkv hB.1.1.1.1.1.1
  rw [if_neg (by simp [hB.1.1.1.1.1.2])] at h1
  exact h1

/-- **A frame in control that does not come to the player's routine keeps the marked bytes** (as `AreaInv.keep_noCutI`) -/
theorem keep_noCutK {v : UInt8} {bs : List Nat} (hc : checkF sy m0 v bs = true) {m : Machine} {i : UInt8} (h0 : FrameKeep.StartK sy m0 m)
    (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hn : ∀ k, (trace m i k).frame = m.frame → (trace m i k).pc ≠ sy.PlayerCtrlRoutine) : ∀ x ∈ bs, (frame m i).ram.get! x = m.ram.get! x := by
  intro b hb
  simp only [checkF, Bool.and_eq_true, List.all_eq_true] at hc
  have hb1 := hc.1.2 b hb
  rcases CtrlKeep.cut_or_end (C := CtrlKeep.cfgOf sy m0 (CtrlKeep.cutTable sy m0 false) b false) hb1 rfl rfl rfl (CtrlKeep.cfg_start _ _ false h0) hcl with
    ⟨k, h1, h2, _, _⟩ | ⟨B, hB, hs⟩
  · exact absurd h1 (hn k h2)
  · simp only [CtrlKeep.endR, Bool.and_eq_true, Bool.not_eq_true'] at hB
    have h1 := hs.rkv hB.1.1
    rw [if_neg (by simp [hB.1.2])] at h1
    exact h1

/-- **The marked bytes at the scroll handler** are those at the player's routine, when the jumpspring's byte is 0 there (as `AreaInv.keep_subsI`) -/
theorem keep_subsK (hc : CtrlKeep.ctrlCheck sy m0 = true) {v : UInt8} {bs : List Nat} (hp : checkF sy m0 v bs = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardF sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hv : CtrlKeep.AreaOK sy v m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hsp : peek (trace m i n₀) sy.JumpspringAnimCtrl = 0)
    {k : Nat} (hk : n₀ ≤ k) (hpc : (trace m i k).pc = sy.PlayerSubs) (hb : ∀ j, n₀ < j → j < k → (trace m i j).pc ≠ sy.PlayerSubs) :
    ∀ x ∈ bs, (trace m i k).ram.get! x = (trace m i n₀).ram.get! x := by
  simp only [checkF, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hp
  generalize CtrlKeep.cutTable sy m0 true = q at hp
  generalize CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q) = cuts at hp
  obtain ⟨⟨hne1, _⟩, hpt⟩ := hp
  have hclK : ∀ n, FrameKeep.CleanK (FrameKeep.guardK sy m0) (FrameKeep.spotOf sy m0).store (trace m i n) := fun n => FrameKeep.cleanK_of_F (hcl n)
  have hV := EdgeStep.watched_at hc h0 hclK hv harr hf0 hfirst
  intro x hx'
  obtain ⟨h1, ht⟩ := hpt x hx'
  have hVS : FrameKeep.Watched (CtrlKeep.valA sy v ++ AreaInv.springW sy) (trace m i n₀) := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact hV w hw
    · simp only [AreaInv.springW, List.mem_cons, List.not_mem_nil, or_false] at hw
      subst hw
      show (trace m i n₀).ram.get! (AreaInv.springI sy) &&& 0xFF = 0 &&& 0xFF
      rw [FrameKeep.and_ff, FrameKeep.and_ff]
      exact hsp
  exact AreaInv.subs_gen (C1 := AreaInv.pbCfgS sy m0 v x cuts) hc rfl rfl rfl rfl rfl h1 ht hne1 h0 hcl hx harr hf0 hfirst hVS hk hpc hb

theorem platNo_of_bad {m : Machine} (h : platBad sy m.pc = false) : PlatformOff.PlatNo sy m := by
  unfold platBad PlatformOff.platAt at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  exact ⟨h.1, h.2⟩

set_option maxRecDepth 100000 in
/-- **One frame in control that comes to the player's routine: from the scroll handler's call on no instruction is at a platform's routine's entry, and the
frame ends with every mark.** The frame starts as in `AreaInv.frame_inv` and with the marks (`KOK M (dom M)`); from the scroll handler's call on its
instructions meet `AreaInv.MissA` and `UpdW`. `hr`, `ha`, `hai` are the checks on the ROM. -/
theorem frame_kinds {v : UInt8} {P : AreaCastle.CP} {M : MarksC} (hr : check sy m0 v P M = true) (ha : SideAcross.check sy m0 v = true)
    (hai : AreaInv.check sy m0 v P = true) {m : Machine} {i : UInt8}
    (h0 : FrameKeep.StartK sy m0 m) (hcl : ∀ n, FrameKeep.CleanK (FrameKeep.guardE sy m0) (FrameKeep.spotOf sy m0).store (trace m i n))
    (hx : ∀ n, FrameKeep.CtlStore sy (trace m i n) = false) (hc : CtrlKeep.ctrlCheck sy m0 = true) (hv : CtrlKeep.AreaOK sy v m)
    (hF : SideAcross.FactsAt sy m i) (hsp : peek m sy.JumpspringAnimCtrl = 0) (hI : AreaInv.Inv P m) (hK : KOK M (dom M) m) {n₀ : Nat}
    (harr : (trace m i n₀).pc = sy.PlayerCtrlRoutine) (hf0 : (trace m i n₀).frame = m.frame) (hfirst : ∀ j, j < n₀ → (trace m i j).pc ≠ sy.PlayerCtrlRoutine)
    (hA : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → AreaInv.MissA P (trace m i n))
    (hS : ∀ n, (trace m i n).frame = m.frame → AreaInv.StairIn sy m0 (trace m i n))
    (hU : ∀ k n, n₀ ≤ k → k ≤ n → (trace m i k).pc = sy.PlayerSubs → (trace m i n).frame = m.frame → UpdW sy m0 M (trace m i n)) :
    ∃ kq, n₀ < kq ∧ (trace m i kq).pc = sy.PlayerSubs ∧ (trace m i kq).frame = m.frame ∧ (∀ j, n₀ < j → j < kq → (trace m i j).pc ≠ sy.PlayerSubs) ∧
      (∀ j, kq ≤ j → (trace m i j).frame = m.frame → PlatformOff.PlatNo sy (trace m i j)) ∧ KOK M (dom M) (frame m i) := by
  obtain ⟨hW, hFk⟩ := check_parts hr
  obtain ⟨hWa, hFc⟩ := AreaInv.check_parts hai
  simp only [AreaInv.checkW, Bool.and_eq_true] at hWa
  obtain ⟨⟨⟨⟨_, hlb⟩, _⟩, _⟩, _⟩ := hWa
  obtain ⟨_, hka⟩ := SideAcross.check_parts ha
  simp only [checkW, Bool.and_eq_true] at hW
  obtain ⟨⟨⟨⟨hl, hlm⟩, hp1⟩, hp2⟩, hp3⟩ := hW
  have hfb := AreaCastle.fb_lt hl
  have hM : ∀ d ∈ dom M, d < 2048 := by
    intro d hd
    have := List.all_eq_true.1 hlm d hd
    simpa using this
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
  rcases CtrlKeep.cut_or_end2 (C := cfgPM sy m0 v q (AfterKeep.q1Cfg sy m0 v P1) P
      (cfgM sy m0 P M (P1.stops.toList.map (startM sy P M))))
      hp1 rfl rfl rfl (CtrlKeep.cfg_start q _ true h0) hclK with ⟨k₀, a1, a2, _, a4, a5, B, _, hB2, hs⟩ | ⟨hno, _⟩
  · have hk0 : k₀ = n₀ := by
      rcases Nat.lt_trichotomy k₀ n₀ with h | h | h
      · exact absurd a1 (hfirst k₀ h)
      · exact h
      · exact absurd harr (a4 n₀ h)
    subst hk0
    have hV := EdgeStep.watched_at hc h0 hclK hv a1 a2 a4
    have hsA := CtrlKeep.sim_toA (W := CtrlKeep.watchA sy m0 v) hs (CtrlKeep.watchA_lt v) hV
    obtain ⟨kq, hkq, hqq, hfq, hdq, hbq, Bq, hatq, hsq⟩ :=
      AfterKeep.q1_run (C := AfterKeep.q1Cfg sy m0 v P1) hp2 rfl rfl (by show 2 ≤ (2 : UInt8).toNat; decide) hB2 hsA a2 a5 hclF hx'
    -- the bytes of `AreaInv` and the marked bytes at the scroll handler's call are those of the frame's start
    have hspn : peek (trace m i k₀) sy.JumpspringAnimCtrl = 0 :=
      ((CtrlKeep.ctrl_keep hc h0 hclK a1 a2 a4).keep sy.JumpspringAnimCtrl (by simp [CtrlKeep.keepA])).trans hsp
    have e1 := AreaInv.keep_cutI hFc h0 hclK a1 a2 a4
    have e2 := AreaInv.keep_subsI hc hFc h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hIq : AreaInv.Inv P (trace m i kq) := AreaInv.inv_of_eq hI (fun d hd => (e2 d hd).trans (e1 d hd))
    have g1 := keep_cutK hFk h0 hclK a1 a2 a4
    have g2 := keep_subsK hc hFk h0 hclF hx hv a1 a2 a4 hspn (Nat.le_of_lt hkq) hqq hbq
    have hKq : KOK M (dom M) (trace m i kq) := by
      intro d hd
      rw [g2 d hd, g1 d hd]
      exact hK d hd
    have f1 := SideAcross.keep_cutA hka h0 hclK a1 a2 a4
    have f2 := SideAcross.keep_subsA hc hka h0 hclF hx hv a1 a2 a4 (Nat.le_of_lt hkq) hqq hbq
    have hIB : SideAcross.InvB sy (trace m i kq) := by
      unfold SideAcross.InvB
      rw [f2 (SideAcross.bcpI sy) (by simp), f2 (SideAcross.sdoI sy) (by simp), f1 (SideAcross.bcpI sy) (by simp), f1 (SideAcross.sdoI sy) (by simp)]
      exact hF.1
    have hsS := AreaInv.sim_setI (P := P) (SideAcross.sim_setB hsq hIB) hIq
    have hsL := simLog (dom M) hsS
    obtain ⟨s1, s2, _, _⟩ := fixC_ok (M := M) hsL (by show KOK M (dom M) (trace m i kq); exact hKq)
    have hw1 : walkM (cfgM sy m0 P M (P1.stops.toList.map (startM sy P M))) (FrameKeep.ctlI sy)
        FrameKeep.fuelK (startM sy P M Bq) = true := hatq
    obtain ⟨hall, hfin⟩ := okM_all (C := cfgM sy m0 P M (P1.stops.toList.map (startM sy P M)))
      (H := fun m => AreaInv.MissA P m ∧ AreaInv.StairIn sy m0 m)
      hM hfb (AreaInv.cov_spI (m0 := m0) hob hcc) hp3 rfl rfl hw1 s1 (by show KOK M (startM sy P M Bq).log (trace m i kq); rw [startM_log]; exact hKq) hfq hdq
      (fun j hj hfj => AreaInv.cleanK_I (hcl j) (hF.2 j hfj) (hA kq j (Nat.le_of_lt hkq) hj hqq hfj))
      (fun j hj hfj => ⟨hA kq j (Nat.le_of_lt hkq) hj hqq hfj, hS j hfj⟩)
      (fun j hj hfj => hU kq j (Nat.le_of_lt hkq) hj hqq hfj) hx'
    exact ⟨kq, hkq, hqq, hfq, hbq, fun j hj hfj => platNo_of_bad (hall j hj hfj), hfin⟩
  · exact absurd harr (hno n₀ hf0)

end Frame
/-! ## Experiments (no part of the proof) -/

/-- the stores through a pointer (`STA (zp),Y`) -/
def ptrSt (E : Env) (pc : UInt16) : Bool := decide (0x8000 ≤ pc) && E.prg.get! (pc &&& E.mask).toNat == 0x91

/-- the key of the SideAcross base: `SideLoop.keyL`, `X`, `Y`, the slot, the marked bytes with one class and the marks -/
def keyY (sy : Syms) (S : FrameKeep.Spot) (G : Guard) (M : MarksC) (oo : Nat) (A : AS) : Nat :=
  let num := fun (b : AB) => b.k.toNat * 256 + (b.v &&& b.k).toNat
  let n := SideLoop.keyL sy S G A
  let n := ((n * 65536 + num A.x) * 65536 + num A.y) * 65536 + num (A.getK oo)
  let n := ((M.filter fun p => p.2.length == 1).map (·.1)).foldl (fun n i => n * 65536 + num (A.getK i)) n
  M.foldl (fun n p => n * 2 + (if A.log.contains p.1 then 1 else 0)) n

/-- the walk on the base of `SideAcross` (its guard, its split `spC`, the zero page taken back), the marks `M`, every store through a pointer as `up` -/
def baseY (sy : Syms) (m0 : Machine) (M : MarksC) : CfgM :=
  let E := PipeEntryRule.envOf m0
  let S := FrameKeep.spotOf sy m0
  let G := SideAcross.guardA sy m0
  { E, ops := (aRows E).toArray, S, G, t := #[], kl := #[], idx := {}, cut := ByteArray.mk (Array.replicate 65536 0),
    key := keyY sy S G M (sy.ObjectOffset &&& 0x7FF).toNat, sp := SideAcross.spC sy E, M, fb := SideRange.zKeep, up := ptrSt E, bad := platBad sy }

def showSK (T : SK) (n : Nat) : String :=
  let top := fun (h : Std.HashMap Nat Nat) => ((h.toList.toArray.qsort fun a b => a.2 > b.2).toList.take 40)
  s!"starts {n}, steps {T.steps}, table keys {T.X.done.size}, pending {T.X.pending.size}, ends {T.ends}, ends without every mark {T.endBad}\n" ++
    s!"fails (pc, n): {top T.fails}\nplatform entries (pc, n): {top T.bad}\n" ++
    s!"first drops (pc, i, n): {(top T.first).map fun p => (p.1 / 4096, p.1 % 4096, p.2)}\n" ++
    s!"known values that dropped a mark (i, v): {(T.stored.toList.map fun p => (p.1 / 256, p.1 % 256))}"

/-- **The experiment of the SideAcross base**: from the states at the scroll handler's call with `SideAcross.setB` and every byte marked -/
def expY (sy : Syms) (m0 : Machine) (v : UInt8) (M : MarksC) (cap : Nat) (lean : Bool := false) : String :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let C := baseY sy m0 M
  let oo := (sy.ObjectOffset &&& 0x7FF).toNat
  let norm := fun (A : AS) => { PrevKeep.normP C.S C.G (if lean then oo :: (M.filter fun p => p.2.length == 1).map (·.1)
    else SideRange.zKeep ++ oo :: (M.filter fun p => p.2.length == 1).map (·.1)) A with log := A.log }
  let starts := P1.stops.toList.map fun B => fixC M { SideAcross.setB sy B with log := dom M }
  showSK (searchK C (FrameKeep.ctlI sy) norm starts cap) starts.length

/-- **The experiment of the AreaInv base** (the walk of `check`) -/
def expI (sy : Syms) (m0 : Machine) (v : UInt8) (M : MarksC) (cap : Nat) : String :=
  let q := CtrlKeep.cutTable sy m0 true
  let cuts := CtrlKeep.cutsOf (CtrlKeep.cfgPz sy m0 q)
  let P1 := AfterKeep.q1Search sy m0 v cuts
  let P := AreaCastle.placesOf sy m0
  let C := { baseM sy m0 P M with up := fun pc => upAt sy m0 pc || ptrSt (PipeEntryRule.envOf m0) pc }
  let starts := P1.stops.toList.map (startM sy P M)
  showSK (searchK C (FrameKeep.ctlI sy) (normM sy m0 P M) starts cap) starts.length

end Smbrta.EnemyKinds
