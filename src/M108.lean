import M107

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

namespace Crest
variable (M:S.Crest v i j h k Q)
include M

theorem stand (hk:Q (S.step v k)=0) (hx:x∈S.plank i j t 0) (hh:S.sl h x=0):
    Summit (S.plank i j t 0) Q x:=by
  refine ⟨hx,fun y hy=>?_⟩
  rw [M.plane_at hy,M.plane_at hx,hh,hk]
  have hn:0≤(S.sl h y:ℝ):=Int.cast_nonneg ((S.sl_iff _).mp hy.1 _)
  push_cast
  linarith only [mul_nonpos_of_nonneg_of_nonpos hn M.down.le]

theorem carrier (ht:t=0 ∨ t=1) (hx:Summit (S.plank i j t 0) Q x)
    (hy:Summit (S.plank i j t 0) Q y):
    x=y+(S.sl k x-S.sl k y) • S.step v k:=
  M.rotate.rotate.tandem (hx.1.2.1.trans hy.1.2.1.symm)
    (hx.1.2.2.trans hy.1.2.2.symm) ((M.drops ht hx).1.trans (M.drops ht hy).1.symm)

omit [Fintype I] M in
theorem segment (hx:Summit (S.plank i j t 0) Q x) (hy:Summit (S.plank i j t 0) Q y)
    (he:y=x+m • d) (hd:S.Walk i j d) (hq:Q d=0) {u:ℤ} (hu:0≤u) (hm:u≤m):
    Summit (S.plank i j t 0) Q (x+u • d):=by
  refine ⟨⟨S.segment hx.1.1 hy.1.1 he hu hm,?_,?_⟩,fun a ha=>?_⟩
  · rw[S.sl_shift,hd.1];simpa using hx.1.2.1
  · rw[S.sl_shift,hd.2];simpa using hx.1.2.2
  rw[map_add,map_zsmul,hq,smul_zero,add_zero];exact hx.2 _ ha

end Crest

end Oda.Concrete.Smooth

