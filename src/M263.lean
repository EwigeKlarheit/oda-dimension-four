import M262

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
namespace Road
variable (L:S.Road i B P Q ξ p q u w a 1 1 0)
include L
variable (D:Focus n u q ρ r F)
include D

variable [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    (hρ:0≤ρ) (K:S.RingChange z i ξ n t F) (H:S.March z i ξ n t F x y)
include A R hρ K H

theorem low_side : dial P x y (n+u) 0<1:=by
  obtain ⟨hρ₁,hρ₂,_,_,_⟩:=L.horizontal D
  have hd:F (X P.d)=F (X P.a)+1-ρ:=by rw[P.d_eq,map_add,map_add,hρ₁,hρ₂];ring
  have e:=H.dial_summit (X P.d) (A.hit P.d).fit.1 K (fun v hv=>by
    linarith only [hd,(L.supremum D A R hρ hv).1]) (r:=0) le_rfl zero_le_one
  have f:=D.dial_ray P x y 0
  rw[H.height] at f
  by_contra! hn
  have he:1≤dial P x y q 0:=by linarith only [hd,e,f,mul_le_mul_of_nonneg_left hn hρ]
  have g:=(H.hinge A L.bot L.L.low.2.2.1 L.L.low.2.2.2 he).2
  rw[H.up_axis] at hn;linarith

theorem high_side : (a:ℝ)≤dial P x y q 1:=by
  obtain ⟨_,_,hρ₃,_,hρ₅⟩:=L.horizontal D
  have hb:F (X Q.b)=F (X P.a)+a-r:=by rw[Pane.e,map_sub] at hρ₃;linarith
  have e:=H.dial_summit (X Q.b) (A.hit Q.b).fit.1 K (fun v hv=>by
    linarith only [hb,(L.supremum D A R hρ hv).2.1]) (r:=1) zero_le_one le_rfl
  have f:=D.dial_ray P x y 1
  rw[H.height] at f
  rcases le_total (dial P x y (n+u) 1) 0 with l|l
  · exact (L.upper_wedge A H l).le
  linarith only [hb,e,f,mul_nonneg hρ l]

end Road

end Oda.Concrete.Smooth

