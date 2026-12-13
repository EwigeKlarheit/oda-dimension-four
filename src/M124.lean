import M123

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


theorem Carries.bottom {D:Swing (S.plank i j 1 0) U s (-F) b} (H:Carries D)
    (J:∀l,Swing (S.plank i j 0 0) U r F l) (O:Orders (S.plank i j 0 0) U r F):
    ∃p,RailEnd J D p:=by
  obtain ⟨v,h,k,Y⟩:=H
  exact Y.rail J (by rwa[neg_neg]) Y.at_corner
    ⟨S.firstSite v k,S.unit_site v k,S.first_kept Y.i0 Y.ik,
      S.first_kept Y.j0 Y.jk,S.first_kept Y.h0 Y.hk,S.first_main Y.k0⟩

theorem Backed.collapse {D:Swing (S.plank i j 0 0) U r F b} (M:Backed D v h k)
    (O:Orders (S.plank i j 0 0) U r F) (P:Orders (S.plank i j 1 0) U s (-F))
    (J:∀l,Swing (S.plank i j 1 0) U s (-F) l) (H:∀l,Carries (J l))
    (hn:¬∃p,RailEnd J D p):
    ∃v₁ v₂:V,∃g:I,∃c:ℤ,S.Triangle v v₁ v₂ i k g h j 1 0 c:=by
  have hm:¬S.Pos i k h j 1 1 0 0:=by
    rintro ⟨x,hx,hi,hk,hh,hj⟩
    exact hn (M.rail J P M.unit ⟨x,hx,hi,hj,hh,hk⟩)
  obtain ⟨g,d,c,v₁,v₂,Y⟩:=M.rotate.rotate.swap.triangle_of_missing hm
  have hd:=Y.slope_sign (J b)
  have he:d=0:=by
    by_contra hh;exact hn (Y.trim M O P (by omega) J H)
  subst d;exact ⟨_,_,_,_,Y⟩

end Oda.Concrete.Smooth

