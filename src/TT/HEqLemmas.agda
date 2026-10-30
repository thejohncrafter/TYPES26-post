module TT.HEqLemmas where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import OpsNotation
open import TT.Syntax
open import TT.Ops

≅-ctx-◆ : ◆ ≅ ◆
≅-ctx-◆ = refl

≅-ctx-,
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → Γ , A ≅ Δ , B
≅-ctx-, refl refl = refl

≅-var-z
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → z {Γ} {A} ≅ z {Δ} {B}
≅-var-z refl refl = refl
  
≅-var-s
  : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
  → {Δ : Ctx} {B : Typ Δ} {w : Var Δ}
  → Γ ≅ Δ → A ≅ B → v ≅ w
  → s {Γ} {A} v ≅ s {Δ} {B} w
≅-var-s refl refl refl = refl

≅-typ-Π
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)}
  → Γ ≅ Δ → A ≅ B → F ≅ G
  → Π A F ≅ Π B G
≅-typ-Π refl refl refl = refl

≅-typ-U
  : {Γ : Ctx}
  → {Δ : Ctx}
  → Γ ≅ Δ
  → U {Γ} ≅ U {Δ}
≅-typ-U refl = refl

≅-typ-E
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → Γ ≅ Δ → t ≅ u
  → E t ≅ E u
≅-typ-E refl refl = refl

≅-trm-`
  : {Γ : Ctx} {A : Typ Γ} {v : Var Γ}
  → {Δ : Ctx} {B : Typ Δ} {w : Var Δ}
  → Γ ≅ Δ → A ≅ B → v ≅ w
  → ` A v ≅ ` B w
≅-trm-` refl refl refl = refl

≅-trm-ƛ
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm (Γ , A)}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm (Δ , B)}
  → Γ ≅ Δ → A ≅ B → F ≅ G → f ≅ g
  → ƛ A F f ≅ ƛ B G g
≅-trm-ƛ refl refl refl refl = refl

≅-trm-·
  : {Γ : Ctx} {A : Typ Γ} {F : Typ (Γ , A)} {f : Trm Γ} {t : Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {G : Typ (Δ , B)} {g : Trm Δ} {u : Trm Δ}
  → Γ ≅ Δ → A ≅ B → F ≅ G → f ≅ g → t ≅ u
  → · A F f t ≅ · B G g u
≅-trm-· refl refl refl refl refl = refl

≅-ops-,
  : {knd : OpKnd}
  → {Γ : Ctx} {σ : Ops knd Γ} {A : Typ Γ}
  → {Δ : Ctx} {τ : Ops knd Δ} {B : Typ Δ}
  → Γ ≅ Δ → σ ≅ τ → A ≅ B
  → σ , A ≅ τ , B
≅-ops-, refl refl refl = refl

≅-ops-wkn
  : {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → wkn A ≅ wkn B
≅-ops-wkn refl refl = refl

≅-ops-sub
  : {Γ : Ctx} {A : Typ Γ} {t : Trm Γ}
  → {Δ : Ctx} {B : Typ Δ} {u : Trm Δ}
  → Γ ≅ Δ → A ≅ B → t ≅ u
  → sub {Γ} {A} t ≅ sub {Δ} {B} u
≅-ops-sub refl refl refl = refl

≅-var⊎trm-inj₁
  : {Γ : Ctx} {v : Var Γ}
  → {Δ : Ctx} {w : Var Δ}
  → Γ ≅ Δ → v ≅ w
  → _≅_ {_} {Var Γ ⊎ Trm Γ} (inj₁ v)
        {_} {Var Δ ⊎ Trm Δ} (inj₁ w)
≅-var⊎trm-inj₁ refl refl = refl

≅-var⊎trm-inj₂
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → Γ ≅ Δ → t ≅ u
  → _≅_ {_} {Var Γ ⊎ Trm Γ} (inj₂ t)
        {_} {Var Δ ⊎ Trm Δ} (inj₂ u)
≅-var⊎trm-inj₂ refl refl = refl

inj-var⊎trm-inj₁
  : {Γ : Ctx} {v : Var Γ}
  → {Δ : Ctx} {w : Var Δ}
  → Γ ≅ Δ
  → _≅_ {_} {Var Γ ⊎ Trm Γ} (inj₁ v)
        {_} {Var Δ ⊎ Trm Δ} (inj₁ w)
  → v ≅ w
inj-var⊎trm-inj₁ refl refl = refl

inj-var⊎trm-inj₂
  : {Γ : Ctx} {t : Trm Γ}
  → {Δ : Ctx} {u : Trm Δ}
  → Γ ≅ Δ
  → _≅_ {_} {Var Γ ⊎ Trm Γ} (inj₂ t)
        {_} {Var Δ ⊎ Trm Δ} (inj₂ u)
  → t ≅ u
inj-var⊎trm-inj₂ refl refl = refl

≅-opres^into
  : {knd : OpKnd}
  → {Γ : Ctx} {x : opres knd Γ} {A : Typ Γ}
  → {Δ : Ctx} {y : opres knd Δ} {B : Typ Δ}
  → Γ ≅ Δ → x ≅ y → A ≅ B
  → opres^into x A ≅ opres^into y B
≅-opres^into refl refl refl = refl

≅-opres^zro
  : {knd : OpKnd}
  → {Γ : Ctx} {A : Typ Γ}
  → {Δ : Ctx} {B : Typ Δ}
  → Γ ≅ Δ → A ≅ B
  → opres^zro {knd} A ≅ opres^zro {knd} B
≅-opres^zro refl refl = refl

≅-opres^nxt
  : {knd : OpKnd}
  → {Γ : Ctx} {x : opres knd Γ} {A : Typ Γ}
  → {Δ : Ctx} {y : opres knd Δ} {B : Typ Δ}
  → Γ ≅ Δ → x ≅ y → A ≅ B
  → opres^nxt x A ≅ opres^nxt y B
≅-opres^nxt refl refl refl = refl

≅-ops-ctx
  : {knd : OpKnd}
  → {Γ : Ctx} {σ : Ops knd Γ}
  → {Δ : Ctx} {τ : Ops knd Δ}
  → Γ ≅ Δ → σ ≅ τ
  → Γ [ σ ] ≅ Δ [ τ ]
≅-ops-ctx refl refl = refl

≅-ops-var
  : {knd : OpKnd}
  → {Γ : Ctx} {v : Var Γ} {σ : Ops knd Γ}
  → {Δ : Ctx} {w : Var Δ} {τ : Ops knd Δ}
  → Γ ≅ Δ → v ≅ w → σ ≅ τ
  → ops-var v σ ≅ ops-var w τ
≅-ops-var refl refl refl = refl

≅-ops-typ
  : {knd : OpKnd}
  → {Γ : Ctx} {A : Typ Γ} {σ : Ops knd Γ}
  → {Δ : Ctx} {B : Typ Δ} {τ : Ops knd Δ}
  → Γ ≅ Δ → A ≅ B → σ ≅ τ
  → A [ σ ] ≅ B [ τ ]
≅-ops-typ refl refl refl = refl

≅-ops-trm
  : {knd : OpKnd}
  → {Γ : Ctx} {t : Trm Γ} {σ : Ops knd Γ}
  → {Δ : Ctx} {u : Trm Δ} {τ : Ops knd Δ}
  → Γ ≅ Δ → t ≅ u → σ ≅ τ
  → t [ σ ] ≅ u [ τ ]
≅-ops-trm refl refl refl = refl

≅-ops-var⊎trm
  : {knd : OpKnd}
  → {Γ : Ctx} {x : Var Γ ⊎ Trm Γ} {σ : Ops knd Γ}
  → {Δ : Ctx} {y : Var Δ ⊎ Trm Δ} {τ : Ops knd Δ}
  → Γ ≅ Δ → x ≅ y → σ ≅ τ
  → x [ σ ] ≅ y [ τ ]
≅-ops-var⊎trm refl refl refl = refl
