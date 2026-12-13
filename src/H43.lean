import H42

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

structure Cut (T : Finset I) : Prop where
  inhabited : Nonempty T
  exactSub : (B.pad h).exactSub (bank S) T
  bounded : (B.pad h).bounded (fun i : T => bank S i)
  wheel : (B.pad h).wheel (fun i : T => bank S i)

theorem get_cut : ∃ T, B.Cut h T := by
  have hp : (B.pad h).broad (bank S) := ⟨embed B.x,B.center h,fun i =>
    by rw [Row.at_int];exact_mod_cast B.inside i⟩
  obtain ⟨T,ht,ht',hb,hw⟩ := (B.pad h).rim _ (W.deck_room U h B.x)
    (W.deck_bounded U h B.x) (W.deck_regular U h B.x) hp
  exact ⟨T,ht,ht',hb,hw⟩

theorem Cut.holds {T : Finset I} (G : B.Cut h T) {x : L4}
    (hx : (B.pad h).holds (fun i : T => bank S i) x) :
    (B.pad h).holds (bank S) x := by
  have ht := (B.pad h).real_of_int _ hx
  exact (B.pad h).int_of_real _ (G.exactSub _ ht.1 (fun k hk => ht.2 ⟨k,hk⟩))

theorem Cut.live {T : Finset I} (G : B.Cut h T) (i : T) :
    ∃ d ∈ W.vert U, S.normal i d ≠ 0 := by
  obtain ⟨e,⟨M⟩,_⟩ := G.wheel i
  have hd := M.hd
  rw [B.axis h] at hd
  refine ⟨_,hd,?_⟩
  have hn : -S.row i M.d = 1 := M.de
  rw [normal,extend_at];exact_mod_cast (show S.row i M.d ≠ 0 by omega)

def cutrow (i : I) : Row := ⟨S.row i,(A.constraints h i).choose - 1 - S.row i z⟩

def Safe (T : Finset I) (y : L4) :=
  (A.pad h).site y ∧ ∀ i ∈ T, S.row i y + 1 ≤ (A.constraints h i).choose

theorem cut_s (i : I) (x : L4) : (A.cutrow h i).s x =
    (A.constraints h i).choose - 1 - S.row i (z-x) := by
  rw [cutrow,Row.s,map_sub];simp;ring

theorem safe_of {T : Finset I} (G : B.Cut h T) {x : L4} (hx : x ∈ A.crew h) :
    A.Safe h T x := by
  refine ⟨hx.1,?_⟩
  intro i hi
  rcases strictly A h i _ hx with hn|hn
  · exact hn
  obtain ⟨d,hd,hd'⟩ := Cut.live B h G ⟨i,hi⟩
  exact (hd' (hn _ hd)).elim

theorem safe_iff {T : Finset I} (x : L4) :
    A.Safe h T (z-x) ↔ (B.pad h).holds (fun i : T => A.cutrow h i) x := by
  rw [Safe,Pad.holds,plane_of A B h]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro hs i
    have := hs i i.property
    rw [cut_s];omega
  intro hs i hi
  have t : 0 ≤ (A.cutrow h i).s x := hs ⟨i,hi⟩
  rw [cut_s] at t
  omega

end Over

end Oda.Concrete.Smooth.Walls

