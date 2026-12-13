import M115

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

namespace Triangle
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 d c)
include Y


theorem spray (ht:0≤t) (ha:0≤a) (he:t+a≤1+d):
    v.val+t • S.step v i+S.step v h+a • S.step v k∈S.plank i j t 0:=by
  obtain ⟨x,hx,hi,hk,hh,hj⟩:=Y.one_cost ht ha he
  have hx':x=v.val+t • S.step v i+S.step v h+a • S.step v k:=by
    have h₁:=Y.base.rotate.swap.formula x
    rw[hi,hk,hh,hj,zero_smul,add_zero,one_smul] at h₁
    exact h₁
  rw[←hx'];exact ⟨hx,hi,hj⟩

theorem wedge (hx:x∈S.plank i j 0 0) (hh:S.sl h x=0):
    ∃a:ℤ,0≤a ∧ a≤1 ∧ x=v.val+a • S.step v k:=by
  have he:0≤S.sl g x:=(S.sl_iff _).mp hx.1 _
  rw[Y.plane,hx.2.1,hx.2.2,hh,mul_zero,mul_zero] at he
  have h₁:=Y.base.formula x
  simp only [hx.2.1,hx.2.2,hh,zero_smul,add_zero] at h₁
  exact ⟨_,(S.sl_iff _).mp hx.1 _,by omega,h₁⟩

theorem spoke (hd:1≤d) (hx:x∈S.plank i j 0 0) (hh:S.sl h x=0):
    x+S.step v h∈S.plank i j 0 0 ∧ x+S.step v h+S.step v k∈S.plank i j 0 0:=by
  obtain ⟨a,ha,hi,hx⟩:=Y.wedge hx hh
  subst x
  have hp:=Y.spray (t:=0) le_rfl ha (by omega)
  have hq:=Y.spray (t:=0) (a:=a+1) le_rfl (by omega) (by omega)
  rw[zero_smul,add_zero,add_smul,one_smul,←add_assoc,add_right_comm v.val] at hq
  rw[zero_smul,add_zero,add_right_comm] at hp
  exact ⟨hp,hq⟩

end Triangle

end Oda.Concrete.Smooth

