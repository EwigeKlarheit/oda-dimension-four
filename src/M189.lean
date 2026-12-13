import M188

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


theorem dovetail_pos (H:Dovetail A E U r s):
    ∃a∈strides A U r,∃b∈strides E U s,a.2-a.1=b.2-b.1:=by
  obtain ⟨x,y,e,hx,he,hy,hf,m,n⟩:=H
  rcases m.cases' with ⟨p,q⟩|⟨p,q⟩ <;> rcases n.cases' with ⟨t,u⟩|⟨t,u⟩
  · exact ⟨(x,x+e),⟨⟨hx,p⟩,⟨he,q⟩⟩,(y,y+e),⟨⟨hy,t⟩,⟨hf,u⟩⟩,by dsimp;abel⟩
  · rw[map_add] at q t;linarith
  · rw[map_add] at p u;linarith
  exact ⟨(x+e,x),⟨⟨he,p⟩,⟨hx,q⟩⟩,(y+e,y),⟨⟨hf,t⟩,⟨hy,u⟩⟩,by dsimp;abel⟩

theorem grade_same {a b : L4×L4} (e:a.2-a.1=b.2-b.1) (U G:Tone):grade U G a=grade U G b:=by
  unfold grade
  rw[←map_sub,←map_sub,e,map_sub,map_sub]

theorem Turns.crown_rise (H:Turns A U r F) (hf:A.Finite):
    Rise (crown A F) U r:=by
  obtain ⟨⟨x,hx,p⟩,y,hy,q⟩:=H
  exact ⟨hf.subset (fun _ h=>h.1),⟨x,hx,p⟩,y,hy,q⟩

structure Tied (S:Smooth V I) (z:L4) (i:I) (F U G:Tone) (r s:ℝ)
    (a b:L4×L4):Prop where
  lo : a∈strides {x|S.NearLip i 0 F x} U r
  hi : b∈strides {x|S.NearLip i 1 F x} U s
  ac : F z < F a.1+F b.1
  ad : F z < F a.1+F b.2
  bc : F z < F a.2+F b.1
  bd : F z < F a.2+F b.2
  slope : grade U G b≤grade U G a
  flat : (F a.1=F a.2 ∧ F b.1=F b.2) ∨ a.2-a.1=b.2-b.1

end Oda.Concrete.Smooth

