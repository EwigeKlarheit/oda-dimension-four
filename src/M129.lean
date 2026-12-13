import M128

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
variable (Y:S.Triangle v v₁ v₂ i k g h j 1 0 c)
include Y


theorem pressure (R:S.Outside z i):1≤c:=by
  have hl:=Y.depth z
  have hh:=Y.frame.walls R
  rw[R.one,zero_mul] at hl
  by_contra! he
  have hv:=mul_nonpos_of_nonpos_of_nonneg (show c≤0 by omega) (R.nonneg j)
  have :=R.nonneg g
  omega

theorem straight (hx:x∈S.plank i j 1 0):
    x=S.firstSite v i+S.sl h x • S.step v h:=by
  obtain ⟨ha,hb⟩:=Y.ray hx
  rw[zero_mul] at hb
  rwa[hb.antisymm ((S.sl_iff _).mp hx.1 _),zero_smul,add_zero] at ha

theorem axis (K:Rise (S.plank i j 1 0) U s) (P:Orders (S.plank i j 1 0) U s (-F)):
    U (S.step v h) * F (S.step v h)<0:=by
  obtain ⟨x,hx,hu⟩:=K.bot
  obtain ⟨y,hy,hv⟩:=K.top
  have ht:Toggles U s x y:=fun h=>hv.not_ge (h.mp hu)
  have he:y=x+(S.sl h y-S.sl h x) • S.step v h:=by
    conv_lhs => rw [Y.straight hy]
    conv_rhs => lhs;rw [Y.straight hx]
    rw [sub_smul];abel
  have hn:=ht.scale P hx hy he
  rwa [AddMonoidHom.neg_apply,mul_neg,neg_pos] at hn

theorem edge_labels (O:Orders (S.plank i j 0 0) U r F)
    (hf:U (S.step v h) * F (S.step v h)≤0) (hx:x∈S.plank i j 0 0):
    (U x≤r ↔ U v≤r) ∨ (U x≤r ↔ U (S.firstSite v k)≤r):=by
  have hm:=Y.frame.formula x
  rw[hx.2.1,hx.2.2,zero_smul,zero_smul,add_zero,add_zero] at hm
  have hg:0≤S.sl g x:=(S.sl_iff _).mp hx.1 _
  rw[Y.plane,hx.2.1,hx.2.2,zero_mul,mul_zero] at hg
  have hk:0≤S.sl k x:=(S.sl_iff _).mp hx.1 _
  rcases show S.sl k x=0 ∨ S.sl k x=1 by omega with hk|hk
  · rw[hk,zero_smul,add_zero] at hm
    exact .inl (O.fixed hf ⟨one_site.mpr (vertex v),Y.frame.i0,Y.frame.j0⟩ hx hm).symm
  rw[hk,one_smul,add_right_comm] at hm
  exact .inr (O.fixed hf ⟨S.unit_site v k,S.first_kept Y.frame.i0 Y.frame.ik,
    S.first_kept Y.frame.j0 Y.frame.jk⟩ hx hm).symm

end Triangle

end Oda.Concrete.Smooth

