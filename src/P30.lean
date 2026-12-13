import P29

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

variable {α : Type*} [Fintype α] {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {a b : α} {β : Bool} {F G : Tone}

namespace Tests39
variable {W : Tone} {r s : ℝ}

omit [Fintype I] in
theorem plain (one : S.D z i=1) :
    S.zoneSites z i false = S.deck i 0 := by
  ext x; exact LowChart.zone_layer one false x

omit [Fintype I] in
theorem flip (one : S.D z i=1) (x : L4) :
    x∈S.deck i 1 ↔ z-x∈S.zoneSites z i true := LowChart.layer_zone one true x

omit [Fintype I] in
theorem summit_flip (one : S.D z i=1) (x : L4) :
    Summit (S.deck i 1) (-F) x ↔ Summit (S.zoneSites z i true) F (z-x) := by
  constructor
  · rintro ⟨hx,hq⟩
    refine ⟨(flip one _).mp hx,fun y hy=>?_⟩
    have e := hq (z-y) ((flip one _).mpr (by rw [sub_sub_cancel];exact hy))
    rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_sub] at e
    rw [map_sub];linarith only [e]
  rintro ⟨hx,hq⟩
  refine ⟨(flip one _).mpr hx,fun y hy=>?_⟩
  have e := hq (z-y) ((flip one _).mp hy)
  rw [map_sub,map_sub] at e
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply];linarith only [e]

omit [Fintype I] in
theorem turn_flip (one : S.D z i=1) (turn : Turns (S.zoneSites z i true) W r F) :
    ∃s, Turns (S.deck i 1) W s (-F) ∧ (∀ x∈S.deck i 1, s<W x ↔ W (z-x)≤r) := by
  let h := turn.rise (zoneSites_finite one true)
  obtain ⟨u,hu,hmin⟩ := h.hi.exists_min_image W h.high
  have cut (x) (hx : x∈S.deck i 1) : W z-W u<W x ↔ W (z-x)≤r := by
    have hg := (h.hi_mem.mp hu).2
    constructor
    · intro e
      by_contra! hgt
      have ne := hmin (z-x) (h.hi_mem.mpr ⟨(flip one _).mp hx,hgt⟩)
      rw [map_sub] at ne
      linarith only [e,ne]
    intro le;rw [map_sub] at le;linarith only [hg,le]
  obtain ⟨⟨x,hx,hp⟩,y,hy,hn⟩ := turn
  have pull (x) (hx : Summit (S.zoneSites z i true) F x) : Summit (S.deck i 1) (-F) (z-x) :=
    (summit_flip one _).mpr (by rw [sub_sub_cancel];exact hx)
  refine ⟨_,⟨⟨_,pull y hy,(cut _ (pull y hy).1).mpr ?_⟩,_,pull x hx,?_⟩,cut⟩
  · rw [sub_sub_cancel];exact hn
  exact le_of_not_gt (fun gt=> hp.not_ge (by
    have e := (cut _ (pull x hx).1).mp gt; rwa [sub_sub_cancel] at e))

theorem order_flip {A E:Set L4} (cut : ∀ x∈E,s<W x ↔ W (z-x)≤r)
    (sub : ∀ x∈E,z-x∈A) (O : Orders A W r G) : Orders E W s G := by
  intro x hx y hy
  have h := O (z-y) ⟨sub y hy.1,lt_of_not_ge (fun h=>hy.2.not_gt ((cut y hy.1).mpr h))⟩
    (z-x) ⟨sub x hx.1,(cut x hx.1).mp hx.2⟩
  rw [map_sub,map_sub] at h
  linarith only [h]

end Tests39

end Oda.Concrete.Smooth
