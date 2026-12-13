import M109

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

theorem cut (ht:t=0 ∨ t=1) (T:Turns (S.plank i j t 0) U r Q) :
    ∃d p,(d=S.step v k ∨ d= -S.step v k) ∧ Summit (S.plank i j t 0) Q p ∧
    Summit (S.plank i j t 0) Q (p+d) ∧ U p≤r ∧ r<U (p+d):=by
  have hq:=M.tie ht T
  obtain ⟨⟨y,hy,h₁⟩,x,hx,h₀⟩:=T
  have h:=M.carrier ht hy hx
  have hd:S.Walk i j (S.step v k):=⟨S.coeff_zero M.i0 M.ik,S.coeff_zero M.j0 M.jk⟩
  rcases le_total (S.sl k x) (S.sl k y) with hh|hh
  · obtain ⟨p,hp⟩:=segment_cross hx hy h₀ h₁ h hd hq (by omega)
    exact ⟨_,_,.inl rfl,hp⟩
  have h₃:y=x+(S.sl k x-S.sl k y) • (-S.step v k):=by
    rwa [smul_neg,← neg_smul,neg_sub]
  obtain ⟨p,hp⟩:=segment_cross hx hy h₀ h₁ h₃ hd.neg (by rw[map_neg,hq,neg_zero]) (by omega)
  exact ⟨_,_,.inr rfl,hp⟩

end Crest

end Oda.Concrete.Smooth

