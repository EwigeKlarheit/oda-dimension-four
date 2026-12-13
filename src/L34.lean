import L33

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

namespace Board
variable (M : S.Board v i j h k)
include M

theorem inside_foil {q:I→ℤ} (A:S.Mask i j t s q)
    (E:∀v:V,∀h k,S.Board v i j h k → ∃ a b,S.Pos i j h k t s a b ∧ a≤q h ∧ b≤q k)
    (H:S.Tender i j t s q) :
    ∃x∈S.plank i j t s,∀l,S.Arch i j l→ S.sl l x≤q l:=by
  classical
  obtain ⟨_,_,⟨u,h₁,hi,hj,_⟩,_⟩:=E _ _ _ M
  obtain ⟨P,h₀,h₂⟩:=M.plane u
  have N:S.Track i j t s P:=⟨⟨v,h,k,M⟩,⟨u,h₁,hi,hj⟩,h₀,by rw [h₂,hi],by rw [h₂,hj]⟩
  obtain ⟨p,hp,hp'⟩:=N.foil_meet A E
  have ok:∃x,P.holds (S.foil i j q) x ∧ P.holds (S.rail i j t s) x:=by
    by_contra hn
    exact hn (P.addition _ _ (N.foil_integral A) N.integral hp hp' (fun a ha=>
      P.from_chord _ _ (N.foil_chord hn H a ha) ha))
  obtain ⟨x,hx,hy⟩:=ok
  refine ⟨x,N.holds.mp hy,fun l hl=>?_⟩
  have :=hx.2 ⟨l,hl⟩
  rw [foil_site] at this;exact sub_nonneg.mp this

end Board

end Oda.Concrete.Smooth

