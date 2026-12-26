"""Append an alignment to an explicitly versioned manifest, preserving every input byte."""

from .adapters import formalization_yaml
from .canonical import loads, sha
from .parser import excluded_path

# mathlib-initiative/formalization.yaml, schema/v0.4.schema.json
SCHEMA_SHA256 = "25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce"


def patch_file(manifest, schema_file, ledger):
    if excluded_path(manifest) or excluded_path(schema_file):
        raise ValueError("excluded manifest or schema")
    schema = schema_file.read_bytes()
    if sha(schema) != SCHEMA_SHA256:
        raise ValueError("expected pinned v0.4 schema")
    try:
        import yaml
        from jsonschema import Draft7Validator
    except ImportError as exc:
        raise ValueError("manifest patching requires the manifest extra") from exc

    class StrictLoader(yaml.SafeLoader):
        def compose_node(self, parent, index):
            if self.check_event(yaml.AliasEvent):
                raise ValueError("ambiguous alias")
            return super().compose_node(parent, index)

        def construct_mapping(self, node, deep=False):
            fields = super().construct_mapping(node, deep=deep)
            if len(fields) != len(node.value) or not all(type(k) is str for k in fields):
                raise ValueError("duplicate or non-string manifest key")
            return fields

    validator = Draft7Validator(loads(schema))

    def read(data):
        try:
            doc = yaml.load(data, Loader=StrictLoader)
        except (yaml.YAMLError, RecursionError) as exc:
            raise ValueError("invalid or unsupported YAML") from exc
        if not isinstance(doc, dict) or doc.get("version") != "v0.4" or not validator.is_valid(doc):
            raise ValueError("invalid v0.4 manifest")
        return doc

    raw = manifest.read_bytes()
    doc = read(raw)
    if "alignment" in doc:
        raise ValueError("existing alignment, use separate appendix")
    join = b"" if raw.endswith(b"\n") else b"\n"
    appendix = formalization_yaml(ledger).encode()
    out = raw + join + appendix
    if read(out) != doc | yaml.safe_load(appendix):
        raise ValueError("unexpected change to original metadata")
    return out
