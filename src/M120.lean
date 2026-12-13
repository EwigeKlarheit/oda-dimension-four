import M119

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


theorem ray (hx:x∈S.plank i j 1 0):
    x=S.firstSite v i+S.sl h x • S.step v h+S.sl k x • S.step v k ∧
      S.sl k x≤d*S.sl h x:=by
  have ht:=Y.base.rotate.swap.formula x
  rw[hx.2.1,hx.2.2,one_smul,zero_smul,add_zero] at ht
  have hn:0≤S.sl g x:=(S.sl_iff _).mp hx.1 _
  rw[Y.plane,hx.2.1,hx.2.2,mul_zero] at hn
  exact ⟨ht,by omega⟩

theorem neighbor (hd:0≤d) (hq:Q (S.step v k)≠0)
    (hx:Summit (S.plank i j 1 0) Q (S.firstSite v i)) (hy:Summit (S.plank i j 1 0) Q y)
    (hu:UnitGap (S.firstSite v i) y):
    ∃a:ℤ,0≤a ∧ a≤d ∧ y=S.firstSite v i+S.step v h+a • S.step v k:=
  hu.fan (Y.ray hy.1).1 ((S.sl_iff _).mp hy.1.1 _) ((S.sl_iff _).mp hy.1.1 _) hd
    (Y.ray hy.1).2 hx hy hq (fun _ ha he=>Y.near ha he)

theorem field (hx:x∈S.plank i j 1 0) (hh:S.sl h x=0):
    x=S.firstSite v i:=by
  obtain ⟨hy,he⟩:=Y.ray hx
  have ht:0≤S.sl k x:=(S.sl_iff _).mp hx.1 _
  rw[hh,mul_zero] at he
  rwa[hh,he.antisymm ht,zero_smul,zero_smul,add_zero,add_zero] at hy

end Triangle

end Oda.Concrete.Smooth

