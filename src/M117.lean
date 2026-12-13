import M116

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


theorem near (ha:0≤a) (hd:a≤d) :
    S.firstSite v i+S.step v h+a • S.step v k ∈ S.plank i j 1 0:=by
  simpa only [firstSite,one_smul] using Y.spray (t:=1) (by decide) ha (by omega)

theorem spread {C:Set L4} (D:Swing A U r F b) (L:A⊆C)
    (O:Orders C U r F) (P:Orders E U s (-F))
    (H:S.plank i j 0 0⊆C) (K:S.plank i j 1 0⊆E)
    (hx:S.firstSite v i∈E) (he:D.step=S.step v k ∨ D.step= -S.step v k)
    (hp:D.hi∈S.plank i j 0 0) (hh:S.sl h D.hi=0)
    (hd:1≤d) (ha:0≤a) (hb:a≤d):
    U (S.firstSite v i)≤s ↔ U (S.firstSite v i+S.step v h+a • S.step v k)≤s:=by
  have hm : S.firstSite v i+S.step v h∈E:=K (by
    simpa using Y.near (a:=0) le_rfl (by omega))
  have hn : S.firstSite v i+S.step v h+S.step v k∈E:=K (by
    simpa using Y.near (a:=1) (by decide) hd)
  obtain ⟨h₁,h₂⟩:=Y.spoke hd hp hh
  have ht:Orders A U r F:=fun x h y g=>O _ ⟨L h.1,h.2⟩ _ ⟨L g.1,g.2⟩
  exact (D.corner L O P hx he hm hn (H h₁) (H h₂)).1.trans
    (D.trace ht P he hm (K (Y.near ha hb)) ha)

end Triangle

end Oda.Concrete.Smooth

