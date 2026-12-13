import M131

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


theorem other (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c) :
    ∃y₁ y₂:V,S.Triangle w y₁ y₂ i k g q j 1 0 c:=by
  obtain ⟨y₁,y₂,m,Y'⟩:=Y.same_pole rfl C
  have he:=Y.plane (S.firstSite w q)
  rw [Y'.plane,S.first_main C.top.h0,mul_one,zero_mul] at he
  have hm:m=0:=by omega
  subst m;exact ⟨_,_,Y'⟩

theorem pole :
    S.firstSite w i=S.firstSite v i+(n+a) • S.step v h ∧ 0≤n+a:=by
  have hi:=S.first_main C.top.i0
  have hj:=S.first_kept C.top.j0 C.top.ij.symm
  have hh:=S.first_kept C.top.h0 C.top.ih.symm
  have hk:=S.first_kept C.top.k0 C.top.ik.symm
  have he:=C.eq (S.firstSite w i)
  rw [hi,hj,hk,mul_one,mul_zero] at he
  have hm:S.sl h (S.firstSite w i)=n+a:=by omega
  have h₁:=C.base.formula (S.firstSite w i)
  rw [hi,hj,hm,hk,one_smul,zero_smul,zero_smul,add_zero,add_zero] at h₁
  exact ⟨h₁,hm ▸ (S.sl_iff _).mp (S.unit_site w i) h⟩

theorem cap (hx:x∈S.plank i j 1 0) (hk:S.sl k x=0) : S.sl h x≤n+a:=by
  have he:=C.eq x
  rw [hx.2.1,hx.2.2,hk,mul_one,mul_zero] at he
  have hh:0≤S.sl q x:=(S.sl_iff _).mp hx.1 _
  omega

end Shelter

end Oda.Concrete.Smooth

