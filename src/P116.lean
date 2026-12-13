import P115

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

namespace End
variable (C : End S i j h k v w y)
include C

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
  {l : I} {u : L4} (hx : x∈S.deck i t) (hd : H x<H w)
  (hu : u∈S.deck i t) (hp : H y<H u)
include M T hx hd hu hp

theorem first_axis (sj : S.sl j x=1) (sh : S.sl h x=0)
    (D : Simple S i j h l t u) : False := by
  have p := C.project M P hx.2 M.p
  have q := C.project M Q hx.2 M.q
  rw [sj,sh,one_mul,zero_mul,add_zero] at p q
  obtain ⟨a,b⟩ := M.down x hx hd
  obtain ⟨c,d⟩ := M.up u hu hp
  rw [M.p] at c
  rw [M.q] at d
  have nn := (S.sl_iff _).mp hu.1
  exact first (C.unimodular M T) (by omega) (by omega)
    (show P u-P w≤ -2 by omega) (show Q u-Q w≤ -2 by omega)
    (C.project M P hu.2 M.p) (C.project M Q hu.2 M.q) (nn j) (nn h) D.minor

theorem last_axis (sj : S.sl j u=1) (sh : S.sl h u=0)
    (D : Simple S i j h k t x) : False := by
  have p := C.project M P hu.2 M.p
  have q := C.project M Q hu.2 M.q
  rw [sj,sh,one_mul,zero_mul,add_zero] at p q
  obtain ⟨a,b⟩ := M.down x hx hd
  obtain ⟨c,d⟩ := M.up u hu hp
  rw [M.p] at c
  rw [M.q] at d
  have nn := (S.sl_iff _).mp hx.1
  exact last (C.unimodular M T) (by omega) (by omega) (sub_pos.mpr a) (sub_neg.mpr b)
    (C.project M P hx.2 M.p) (C.project M Q hx.2 M.q) (nn j) (nn h) D.minor

end End
end Edge35

end Oda.Concrete.Smooth
