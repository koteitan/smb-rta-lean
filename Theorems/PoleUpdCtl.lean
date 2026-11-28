import Theorems.PoleTileCtl
import Theorems.PoleUpd

/-!
# The block objects' saved rows and low bytes at control above ground: from the rows of the change

`PoleUpd.invU_frames` carries `PoleUpd.InvU` (each of the block objects' saved rows and low bytes has one of its allowed values) from the machine at control above ground to
the start of each frame up to the touch's frame. Here `InvU` at control is proved, as `PoleTileCtl.watch₀` proves the two watched bytes there: the rows of the
change out of the side pipe (`SideChangeSound`) cover the machine at control (`SidePause.EndRunQ.inRows`), and in every state of the rows that has control
every value of each saved byte that the state allows is allowed (`invCheckK`, a check on the ROM). So the machine at control has `InvU` (`EndRunQ.invU`, `invU₀` on a real run of
the route).

There is no game data in this file. Page: `1-1/f-6-17-26-PoleUpd.md`.
-/

namespace Smbrta.PoleUpdCtl

open TaintRun (AS Sim Env)
open SideChangeEnd (Row Ctx InvL knowsAd mOf)
open PoleUpd (UP uI setOf inRs allIn InvU upOf)

/-- a state of a row: it knows the bytes of control, and if it has control, every value of each saved byte that the state allows is an allowed value -/
def rowU (sy : Syms) (U : UP) (S : AS) : Bool :=
  (SurfaceFrames.ctlBytes sy).all (knowsAd S) &&
    (!controllable sy (mOf S) || (uI U).all fun i => decide (i < 2048) && allIn (setOf U i) (S.getK i))

/-- every state of the rows -/
def rowsU (sy : Syms) (U : UP) (l : List Row) : Bool := l.all fun r => r.R.all (rowU sy U)

/-- **The check on the ROM**: the saved bytes have allowed values in every state with control of the rows of the change out of the side pipe -/
def invCheckK (sy : Syms) (m0 : Machine) (nm nx : PipeTransitionAll.Names) (e : Machine) (A B : Nat) (R : StepWrites.Rt) : Bool :=
  rowsU sy (upOf sy m0) ((SideChangeSound.rowsOf sy nm nx e A B R).map (·.row))

variable {sy : Syms}

/-- a covered machine with control has `InvU` -/
theorem inv_of_state {E : Env} {F : Nat × UInt8} {U : UP} {S : AS} {m : Machine} (hs : Sim E F S m) (hr : rowU sy U S = true)
    (h : controllable sy m = true) : ∀ i ∈ uI U, inRs (setOf U i) (m.ram.get! i).toNat = true := by
  simp only [rowU, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hr
  obtain ⟨hk, hr⟩ := hr
  rcases hr with h1 | h1
  · have := SurfaceFrames.controllable_of_known hs hk h
    rw [this] at h1
    cases h1
  · intro i hi
    have h2 := List.all_eq_true.1 h1 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact List.all_eq_true.1 h2.2 _ (SideRange.mem_valsAll (hs.ram i h2.1))

theorem inv_of_invL {C : Ctx} {U : UP} :
    ∀ {l : List Row}, rowsU sy U l = true → ∀ {m : Machine}, InvL C l m → controllable sy m = true → ∀ i ∈ uI U, inRs (setOf U i) (m.ram.get! i).toNat = true
  | [], _, _, h, _ => by cases h
  | r :: t, hl, _, h, hc => by
    simp only [rowsU, List.all_cons, Bool.and_eq_true] at hl
    rcases h with ⟨S, hS, hs⟩ | h
    · exact inv_of_state hs (List.all_eq_true.1 hl.1 S hS) hc
    · exact inv_of_invL hl.2 h hc

section
variable {nm nx : PipeTransitionAll.Names} {e : Machine} {A B : Nat} {R : StepWrites.Rt} {es : List Machine} {m0 : Machine}

/-- **The machine at control has `InvU`**, on a real run of the change, from the rows of `SideChangeSound` (the run of `SidePause`) -/
theorem EndRunQ.invU (S : SideChangeBound.Statement sy nm e es A B) (T : SideChangeSound.EndStatementK sy nm nx e A B R) (Q : SidePause.PipeQ sy nm nx e A B R)
    (hk : invCheckK sy m0 nm nx e A B R = true) (R' : SidePause.EndRunQ sy nm nx e A) (hc : ∀ n, R'.a ≤ n → n < R'.b → controllable sy (R'.seq n) = false) :
    InvU sy m0 (R'.seq R'.b) :=
  inv_of_invL hk (SideChangeSound.invL_of_invS (SidePause.EndRunQ.inRows S T Q R' hc)) R'.atCtl

end

section
open Route

variable {m0 : Machine} {N : Nat} {D : Int} {rN : RoomJoin.Nums}
  {b : Machine} {vs : List Jump.VS} {PA : PoleJoin.Box} {Ts J Nc : Nat} {F : Int} {q t0 : Nat} {nm₁ : PipeTransitionAll.Names} {d₁ : PipeChangeEnd.Data}
  {nm₂ nx₂ nmS : PipeTransitionAll.Names} {fc : FlagRule.Ctx} {tc : TitleStart.Ctx}

/-- **The saved bytes at control above ground**, on the real machines: from the last rows of the change, under the same conditions as `PoleTileCtl.watch₀`.
`hm` is the check on the ROM -/
theorem invU₀ {es : List Machine} {rt : StepWrites.Rt} (hS : SideChangeBound.Statement sy nm₂ (SideTransition.entry m0) es 160 122)
    (hT : SideChangeSound.EndStatementK sy nm₂ nx₂ (SideTransition.entry m0) 160 122 rt) (hQ : SidePause.PipeQ sy nm₂ nx₂ (SideTransition.entry m0) 160 122 rt)
    (hR : RoomChecks sy m0 nm₁ d₁ nm₂ nx₂ nmS)
    (hm : invCheckK sy m0 nm₂ nx₂ (SideTransition.entry m0) 160 122 rt = true)
    (hB : TitleStart.check sy tc t0 = true) (hK : EntryKeep.Checks sy m0 d₁ tc) (R : Run sy m0 N D rN b vs PA Ts J Nc F q t0 nm₁ d₁ nm₂ nx₂ nmS fc tc) :
    InvU sy m0 (R.pole.seq 0) := by
  rw [R.atCtl]
  exact EndRunQ.invU hS hT hQ hm ((R.chgK hR hB hK).run₂ hR (R.entry₁ hB hK)) R.chg.ctlFirst₂

end

end Smbrta.PoleUpdCtl
