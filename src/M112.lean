import M111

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

structure Backed (D:Swing (S.plank i j t 0) U r F b) (v:V) (h k:I) : Prop extends
    S.Crest v i j h k (directed b D.forward) where
  tie : directed b D.forward (S.step v k)=0
  moves : D.step=S.step v k ∨ D.step= -S.step v k

def Carries (D:Swing (S.plank i j t 0) U r F b):=∃v:V,∃h k,Backed D v h k

theorem form_swing (M:S.Flank i j) (ht:t=0 ∨ t=1)
    (H:Rise (S.plank i j t 0) U r) (J:Rise (S.plank i j m 0) U s)
    (O:Orders (S.plank i j t 0) U r F)
    (P:Orders (S.plank i j m 0) U s (-F)) (b:Bool):
    ∃D:Swing (S.plank i j t 0) U r F b,Carries D:=by
  obtain ⟨a,ha,h₁⟩:=H.aim O b
  obtain ⟨v,h,k,N⟩:=M.crest (J.nontriv P ha b)
  obtain ⟨d,p,hd,hp,hq,h₃,h₄⟩:=N.cut ht h₁
  let D:Swing (S.plank i j t 0) U r F b:=⟨p,p+d,a,ha,hp,hq,h₃,h₄⟩
  have he:D.step=d:=by change p+d-p=d;abel
  exact ⟨D,v,h,k,N,N.tie ht h₁,he.symm ▸ hd⟩

end Oda.Concrete.Smooth

