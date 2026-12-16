"""Paired reduced-size performance experiment; no post-hoc configuration selection."""
import ablation_trials

ablation_trials.CONFIGS = [(policy, 256) for policy in ("off", "footprint", "adaptive", "stable")]

if __name__ == "__main__":
    raise SystemExit(ablation_trials.main())
