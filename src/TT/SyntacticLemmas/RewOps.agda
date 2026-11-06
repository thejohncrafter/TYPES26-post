module TT.SyntacticLemmas.RewOps where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma
open import TT.SyntacticLemmas.RewWkn
open import TT.SyntacticLemmas.RewSub
open import TT.SyntacticLemmas.RewRew

rew-ops-ctx
  : {knd : OpKnd}
  → (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → Δ [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ Δ [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-ops-ctx {Wkn} = rew-wkn-ctx
rew-ops-ctx {Sub} = rew-sub-ctx
rew-ops-ctx {Rew} = rew-rew-ctx

rew-ops-typ
  : {knd : OpKnd}
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → A [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ A [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-ops-typ {Wkn} = rew-wkn-typ
rew-ops-typ {Sub} = rew-sub-typ
rew-ops-typ {Rew} = rew-rew-typ

rew-ops-trm
  : {knd : OpKnd}
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T₁ T₂ : Typ Γ)
  → (te : Telescope (Γ , T₁) Δ)
  → t [ tele te (rew T₁ T₂) ] [ tele (te [ rew T₁ T₂ ]) (σ , T₂) ]
  ≅ t [ tele te (σ , T₁)    ] [ tele (te [ σ , T₁ ]) (rew (T₁ [ σ ]) (T₂ [ σ ])) ]
rew-ops-trm {Wkn} = rew-wkn-trm
rew-ops-trm {Sub} = rew-sub-trm
rew-ops-trm {Rew} = rew-rew-trm
