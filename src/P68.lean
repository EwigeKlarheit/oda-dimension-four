import P67

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

open LowChart
variable {β : Bool} {e r s : L4}

/-- §38.1 as a finite restriction on upward rays. No generic uniqueness
assumption on the minimizing site or regularity assumption on E. -/
theorem no_swing (one : S.D z i=1) (U : S.Triad i H e r s P Q)
    (M : Pit (S.zoneSites z i β) H P Q w)
    (D : Swing (S.zoneSites z i β) H P Q w F G) : False := by
  have fin := zoneSites_finite one β
  obtain ⟨A,x,_,L,hx,h₁,p,_⟩ := D.turn M fin (P w-1) le_rfl (by omega)
  obtain ⟨B,_,y,R,_,_,_,hy,h₂,q⟩ := D.turn M fin (P w) (by omega) le_rfl
  exact no_zone one U M L R hx h₁ (by omega) hy h₂ q

/-- A convenient choice of the two endpoint forms for the positive
orientation. The second endpoint is allowed zero x coefficient. -/
theorem make_swing {a b:ℤ} (ha : 0<a) (hb : 0<b)
    (pos : (upper A H w).Nonempty)
    (h₁ : ∀x, Wins A H w (asTone ((-a) • P+b • Q)) x → P x<P w)
    (h₂ : ∀x, Wins A H w (asTone Q) x → P w<P x) :
    Swing A H P Q w (asTone ((-a) • P+b • Q)) (asTone Q) := by
  refine ⟨pos,h₁,h₂,?_⟩
  intro t ht l
  obtain ⟨hz,hp⟩ := ht
  refine ⟨(1-t)*a,(1-t)*b+t,l,mul_pos (sub_pos.mpr hp) (Int.cast_pos.mpr ha),
    add_pos (mul_pos (sub_pos.mpr hp) (Int.cast_pos.mpr hb)) hz,?_⟩
  intro x
  simp only [tip_at,braid_at,asTone_at,AddMonoidHom.add_apply,AddMonoidHom.smul_apply,
    zsmul_eq_mul,Int.cast_id]
  push_cast;ring

end Ridge38

end Oda.Concrete.Smooth
