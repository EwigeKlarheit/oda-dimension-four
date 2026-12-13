import M134

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b l : Bool}

variable {g:I} {v₁ v₂:V} {c d a n:ℤ}

variable {w:V} {q:I} {b e:ℤ}

namespace Shelter
variable (C:S.Shelter v w i j h k q n a b e)
include C


theorem scions (t:ℤ):
    S.scion w i j k t=S.scion v i j k t+(n+a+b+e*t) • S.step v h:=by
  obtain ⟨hi,hj,hq,hk⟩:=C.top.bud t
  have hh:=C.eq (S.scion w i j k t)
  rw [hi,hj,hk,hq,mul_one,mul_one] at hh
  have hk':S.sl h (S.scion w i j k t)=n+a+b+e*t:=by omega
  have he:=C.base.formula (S.scion w i j k t)
  rw [hi,hj,hk',hk,one_smul,one_smul,add_right_comm (v.val+_+_)] at he
  exact he

theorem column (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
    (ht:0≤t) (hc:t≤c):
    0≤n+a+b+e*t ∧ ∀u:ℤ,0≤u → u≤n+a+b+e*t →
       S.scion v i j k t+u • S.step v h ∈ S.shelf i j 1:=by
  obtain ⟨_,_,Y'⟩:=C.other Y
  have hv:=Y.scion_in ht hc
  have hw:=Y'.scion_in ht hc
  constructor
  · have hh:0≤S.sl h (S.scion w i j k t):=(S.sl_iff _).mp hw.1 _
    rw[C.scions t,S.sl_shift,S.coeff_unit C.base.h0,(C.base.bud t).2.2.1] at hh
    linarith only [hh]
  intro u hu hb
  refine .inr ⟨S.segment hv.1 hw.1 (C.scions t) hu hb,?_,?_⟩
  · rw[S.sl_shift,S.coeff_zero C.base.i0 C.base.ih,hv.2.1];ring
  rw [S.sl_shift,S.coeff_zero C.base.j0 C.base.jh,hv.2.2];ring

end Shelter

end Oda.Concrete.Smooth

