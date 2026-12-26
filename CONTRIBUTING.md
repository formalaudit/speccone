# Contributing

Use a Python 3.10+ virtual environment. Install with `python -m pip install -e '.[test]'` and run `OMP_NUM_THREADS=1 pytest -q`. The portable tests run offline. Optional project regressions require your own matching snapshots.

For a rule change, include a small reproducer and a nearby legitimate use. Test both the finding and its evidence level. A new witness should specify its goal, quantifier direction, valid inputs and the case it cannot refute. Keep REVIEW in all evaluation denominators.

Please supply synthetic fixtures or permission to redistribute any excerpts. Keep credentials, proprietary materials, generated build trees and large exports out of changes. For corrections or removal requests, identify the record digest and describe the requested correction to the maintainers. Consent to publish an audit is separate from access to its source.

For the complete web check, include the `space` extra with Python 3.13. Edit the shared implementation under `speccone/web/` or the corresponding static engine module. Run `OMP_NUM_THREADS=1 python3 ci/sync_space.py` and check the copy with `OMP_NUM_THREADS=1 python3 -S hf_space/local_server.py --check`. Update the allowlist if a static module acquires a new dependency. Keep Space-only hosting dependencies out of the base installation.
