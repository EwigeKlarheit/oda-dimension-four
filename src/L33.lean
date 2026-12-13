import L32

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

variable {e f : ℤ}

def Tender (S:Smooth V I) (i j:I) (t s:ℤ) (q:I→ℤ) :=
  ∀ v:V,∀h k,S.Board v i j h k→ 0<q h →
    (∃m≤q h,S.edgeAt i j t s h m) ∨ (∀y∈S.plank i j t s,S.sl k y=0)
namespace Track
variable {P : Pad} {q:I→ℤ} (N : S.Track i j t s P)
include N

theorem foil_chord (bad:¬∃x,P.holds (S.foil i j q) x ∧ P.holds (S.rail i j t s) x)
    (H:S.Tender i j t s q) (h:{h//S.Arch i j h})
    (C:P.critical (S.foil i j q) (S.rail i j t s) (S.foil i j q h)) :
    P.chordAt (S.rail i j t s) (S.foil i j q h) :=by
  obtain ⟨p,hp,hp',he⟩:=C.1
  rw [foil_value,sub_eq_zero] at he
  have hn (x:L4):p≠embed x:=by
    rintro rfl
    refine bad ⟨x,⟨hp.1,fun a=>?_⟩,N.holds.mpr ?_⟩
    · have :=hp.2 a;rw [Row.at_int] at this;exact_mod_cast this
    obtain ⟨_,_,_,M⟩:=N.chart
    exact M.rail_actual N.nonempty (N.body.mp hp')
  obtain ⟨v,k,M⟩:=h.property
  have get: ∃m≤q h,S.edgeAt i j t s h m:=by
    by_cases a:q h≤0
    · exact ⟨q h,le_rfl,M.cost_chord (N.body.mp hp') hn he.symm N.nonempty
        (fun y hy=>a.trans ((S.sl_iff y).mp hy.1 _))⟩
    rcases H _ _ _ M (by omega) with e|e
    · exact e
    exact (M.line_zero (N.body.mp hp') hn he.symm N.nonempty e).elim
  obtain ⟨m,hm,x,hx,y,hy,hne,h₁,h₂⟩:=get
  exact ⟨x,y,N.holds.mpr hx,N.holds.mpr hy,hne,by rw [foil_site,foil_site,h₁,h₂],
    by rw [foil_site,h₁];exact sub_nonneg.mpr hm⟩

end Track

end Oda.Concrete.Smooth

