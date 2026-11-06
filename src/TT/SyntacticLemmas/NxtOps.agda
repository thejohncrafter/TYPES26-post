module TT.SyntacticLemmas.NxtOps where

open import Relation.Binary.HeterogeneousEquality using (_≅_; refl)
open Relation.Binary.HeterogeneousEquality.≅-Reasoning
open import Data.Sum using (_⊎_; inj₁; inj₂)

open import TT.SyntacticLemmas.GenericLemma
open import TT.SyntacticLemmas.NxtWkn
open import TT.SyntacticLemmas.NxtSub
open import TT.SyntacticLemmas.NxtRew

nxt-ops-ctx
  : {knd : OpKnd}
  → (Δ : Ctx)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → Δ [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ Δ [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-ops-ctx {Wkn} = nxt-wkn-ctx
nxt-ops-ctx {Sub} = nxt-sub-ctx
nxt-ops-ctx {Rew} = nxt-rew-ctx

nxt-ops-typ
  : {knd : OpKnd}
  → {Δ : Ctx} (A : Typ Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → A [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ A [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-ops-typ {Wkn} = nxt-wkn-typ
nxt-ops-typ {Sub} = nxt-sub-typ
nxt-ops-typ {Rew} = nxt-rew-typ

nxt-ops-trm
  : {knd : OpKnd}
  → {Δ : Ctx} (t : Trm Δ)
  → {Γ : Ctx} (σ : Ops knd Γ) (T : Typ Γ)
  → (te : Telescope Γ Δ)
  → t [ tele te (wkn T) ] [ tele (te [ wkn T ]) (σ , T)     ]
  ≅ t [ tele te σ       ] [ tele (te [ σ ]) (wkn (T [ σ ])) ]
nxt-ops-trm {Wkn} = nxt-wkn-trm
nxt-ops-trm {Sub} = nxt-sub-trm
nxt-ops-trm {Rew} = nxt-rew-trm
