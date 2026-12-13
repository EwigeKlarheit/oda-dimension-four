import M122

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

variable {D:Swing (S.plank i j 0 0) U r F b} (M:Backed D v h k)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F)) (hd:1≤d)
include M O P hd


theorem trim (J:∀l,Swing (S.plank i j 1 0) U s (-F) l) (H:∀l,Carries (J l)):
    ∃p,RailEnd J D p:=by
  obtain ⟨p,hp,hq,hp',ha,hb⟩:=Y.first_pair M O P hd J
  refine ⟨p,hp,hq,ha,hb,fun l=>?_⟩
  rw[M.plane_at (J l).isTip.1,M.plane_at hp,hp',M.tie]
  have h₁:(1:ℝ)≤S.sl h ((J l).which b):=by exact_mod_cast Y.drops_tips M O P hd (J l) (H l)
  push_cast
  linarith only [mul_le_mul_of_nonpos_right h₁ M.down.le]

omit M O P hd in
theorem slope_sign (J:Swing (S.plank i j 1 0) U s F' l) : 0≤d:=by
  by_contra! hn
  have ht (x:L4) (hx:x∈S.plank i j 1 0) : x=S.firstSite v i:=by
    have he:0≤S.sl k x:=(S.sl_iff _).mp hx.1 _
    have hh:0≤S.sl h x:=(S.sl_iff _).mp hx.1 _
    apply Y.field hx
    by_contra hh'
    exact (he.trans (Y.ray hx).2).not_gt (mul_neg_of_neg_of_pos hn (hh.lt_of_ne (Ne.symm hh')))
  have hu:=(ht _ J.low.1).trans (ht _ J.high.1).symm
  exact J.up.not_ge (hu ▸ J.cut)

end Triangle

end Oda.Concrete.Smooth

