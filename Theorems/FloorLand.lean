import Theorems.RoomStand
import Theorems.RoomLand

/-!
# Before `t0`: the floor stops every fall, and the vertical page stays 1

Item 1-1-c-7-8-13 (round 46). From round 44 to round 45 the field `RoomJoin.RoomRun.floorLand` said: a frame before `C + goalF + aboveF` that starts in the air at most at
the floor's height and ends in the air falling ends at most at the floor's height. As a fact of one frame it needs the vertical page 1 at the frame's start: above the
screen's top the collision routine does nothing, and a fall goes on below the floor's height byte. So `RoomJoin.RoomRun.floorHigh_of` proves the old field (d)
`floorEnd` with the vertical page in the induction, with no field. This file has two pieces it needs from the room's walks:

* `stand_frameH`, `stand_roomH`: a frame that starts standing with no new press of A keeps the vertical page (the walk of `RoomStand` keeps the bytes of
  `RoomStand.vRestS`, which hold it);
* `winB`, `win_spec`: the landing's checks of `RoomLand` (`RoomLand.Checks`) on every height of the floor's row from the floor's height to `RoomJoin.landY`,
  in one check on the ROM: at the end of its move a fall on such a height lands, for every horizontal coordinate below `xB`.

The other pieces are walks that exist: the vertical page of a frame in the air (`RoomFall.high_room`, `RoomHigh.air_roomH`) and of a takeoff (`RoomHigh.jump_roomH`).
`Route.Run.roomStandH`, `roomHighR`, `roomJumpH`, `roomLandW` put them on the room's frames (`RoomJoin.RoomRun.InRoom.standH`, `highR`, `jumpH`, `landW`).

There is no game data in this file. Page: `1-1/c-7-8-13-FloorLand.md`.
-/

namespace Smbrta.FloorLand

open PipeTransition (frame)
open PipeTransitionAll (Names)
open PipeEntryRule (trace)
open ScreenPage (Places SiteOK CfgS RoomCond)
open RoomVert (I vKeep OKV)
open RoomStand (vRestS StandAt phS finS apartS after_RS nopress_of vRestS_sub)

/-! ## A frame that starts standing keeps the vertical page -/

section
variable {sy : Syms} {S' : UInt8} {pz : Nat} {E : TaintRun.Env} {P : Places} {r : Machine} {K : List (Nat × UInt8)} {CA CS : CfgS} {Fa Fs : Nat}

/-- **A frame of the room that starts standing with no new press of A keeps the vertical page.** As `RoomStand.stand_frame`: the walk to the player's routine keeps the
vertical page (`RoomVert.vKeepA`), and the walk from there standing keeps the bytes of `RoomStand.vRestS`, among them the vertical page (`RoomStand.after_RS`) -/
theorem stand_frameH (hpz : pz < 2048) (hA : OKV (RoomVert.phA sy E S' pz) E P r K CA Fa) (hfA : ∀ B, CA.fin B = true → B.pc ≠ sy.PlayerCtrlRoutine)
    (hS : OKV (phS sy E P) E P r K CS Fs) (hfS : CS.fin = finS sy P r) (hap : apartS sy P = true) {M : Machine} {i : UInt8} {k : Nat}
    (hm : RoomCond E r K M) (hk : ∀ j, SiteOK P (trace M i j)) (hR : (trace M i k).pc = sy.PlayerCtrlRoutine) (hst : peek M sy.Player_State = 0)
    (hn : (FrameModel.readIn sy (trace M i k)).jump = false)
    (hrt : (frame M i).ram.get! P.rtI = r.ram.get! P.rtI) :
    peek (frame M i) sy.Player_Y_HighPos = peek M sy.Player_Y_HighPos := by
  obtain ⟨a1, a2, _, a4⟩ := RoomVert.before_R hpz hA hfA hm hk
  have hfk : (trace M i k).frame = M.frame := a4 k hR
  have hfirst : ∀ j, j < k → (trace M i j).pc ≠ sy.PlayerCtrlRoutine := fun j hj hR' => a2 j k hj hR' hfk hR
  have hkeep := a1 k hfk hfirst
  have eq : ∀ a : UInt16, I a ∈ vKeep sy → peek (trace M i k) a = peek M a := fun a ha => hkeep _ (List.mem_append_left _ ha)
  have hs0 : peek (trace M i k) sy.Player_State = 0 := by rw [eq sy.Player_State (by simp [vKeep])]; exact hst
  have hstd : StandAt sy (trace M i k) := ⟨hs0, nopress_of hs0 hn⟩
  obtain ⟨e1, _⟩ := (after_RS hS hfS hap hm hk).2 k hR hfk hstd hrt
  have hm1 : I sy.Player_Y_HighPos ∈ vRestS sy := by simp [vRestS]
  show (frame M i).ram.get! (I sy.Player_Y_HighPos) = M.ram.get! (I sy.Player_Y_HighPos)
  rw [← hkeep _ (vRestS_sub sy _ hm1)]
  exact e1 _ hm1

end

/-- **A frame of the room that starts standing with no new press of A keeps the vertical page**, on the room: `stand_frameH` with the checks of `RoomVert` and
`RoomStand` -/
theorem stand_roomH {sy : Syms} {nm : Names} {m0 : Machine} {h kk : Nat} (hV : RoomVert.VChecks sy nm m0 h kk) (hS : RoomStand.SChecks sy nm m0) {M : Machine}
    {i : UInt8} {k : Nat}
    (hm : RoomCond (ScreenPage.envR sy nm m0) (ScreenPage.refR m0) (RoomMap.knownT sy nm m0) M) (hs : ∀ j, SiteOK (ScreenPage.placesR sy nm m0) (trace M i j))
    (hR : (trace M i k).pc = sy.PlayerCtrlRoutine) (hst : peek M sy.Player_State = 0)
    (hn : (FrameModel.readIn sy (trace M i k)).jump = false)
    (hrt : (frame M i).ram.get! (ScreenPage.placesR sy nm m0).rtI = (ScreenPage.refR m0).ram.get! (ScreenPage.placesR sy nm m0).rtI) :
    peek (frame M i) sy.Player_Y_HighPos = peek M sy.Player_Y_HighPos :=
  stand_frameH (CtrlKeep.pauseI_lt sy m0) (RoomVert.okV_of_check hV.a) (fun B hB => RoomVert.finA_pc hB) (RoomVert.okV_of_check hS.c) rfl hS.apart hm hs hR hst
    hn hrt

/-! ## The landing's checks on the floor's row -/

/-- the landing's checks of `RoomLand` on one height, as one test: the family of walks for the horizontal coordinates below `xB`, the cells, the reference; the room's
walk with the watch (`RoomLand.controlCheck`) is the same for every height, and `winB` runs it once -/
def checksB (sy : Syms) (nm : Names) (m0 : Machine) (xB : Nat) (y : UInt8) : Bool :=
  RoomLand.family sy (FrameModel.Rom.of m0) (ScreenPage.placesR sy nm m0) (RoomCollision.places sy m0) (SideFrame.screenI sy m0) (RoomMap.mapRef m0)
      (RoomLand.refQ sy m0 y) ((List.range xB).map Nat.toUInt8) ((RoomLand.refQ sy m0 y).s - 2) (y &&& 0xF0) 2000 &&
    RoomLand.cellsOK sy (FrameModel.Rom.of m0) (ScreenPage.placesR sy nm m0) (RoomCollision.places sy m0) (RoomMap.mapRef m0) (RoomLand.refQ sy m0 y)
      (RoomBlocks.coinsOf (ScreenPage.placesR sy nm m0)) ((List.range xB).map Nat.toUInt8) &&
    RoomLand.refCheck sy m0 y

/-- **The check on the ROM**: the room's walk with the watch, `xB` at most 256, and the landing's checks on every height from the floor's height to `landY` -/
def winB (sy : Syms) (nm : Names) (m0 : Machine) (xB : Nat) : Bool :=
  RoomLand.controlCheck sy nm m0 && decide (xB ≤ 256) &&
    (List.range 256).all fun v => !(decide (Jump.groundY sy ≤ v) && decide (v ≤ (RoomJoin.landY sy).toNat)) || checksB sy nm m0 xB v.toUInt8

/-- **What `winB` gives**: `RoomLand.Checks` on every height from the floor's height to `landY` -/
theorem win_spec {sy : Syms} {nm : Names} {m0 : Machine} {xB : Nat} (h : winB sy nm m0 xB = true) :
    ∀ y : UInt8, Jump.groundY sy ≤ y.toNat → y.toNat ≤ (RoomJoin.landY sy).toNat → RoomLand.Checks sy nm m0 xB y := by
  intro y h1 h2
  unfold winB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hx⟩, hw⟩ := h
  have hv := hw y.toNat (List.mem_range.2 y.toNat_lt)
  simp only [UInt8.ofNat_toNat, Nat.toUInt8_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv
  rcases hv with (hv | hv) | hv
  · exact absurd h1 hv
  · exact absurd h2 hv
  · unfold checksB at hv
    simp only [Bool.and_eq_true] at hv
    obtain ⟨⟨hf, hcl⟩, hr⟩ := hv
    exact ⟨hf, hcl, hc, hr, hx⟩

end Smbrta.FloorLand
