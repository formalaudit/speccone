"""Hugging Face Gradio Space. Run local_server.py for a stdlib-only preview."""

from __future__ import annotations

import asyncio
import importlib.util
import os
import time

os.environ.update(
    OMP_NUM_THREADS="1",
    OPENBLAS_NUM_THREADS="1",
    MKL_NUM_THREADS="1",
    GRADIO_ANALYTICS_ENABLED="False",
    HF_HUB_DISABLE_TELEMETRY="1",
)
if __package__:
    from . import service
    from . import ui_renderer as ui
else:
    import service
    import ui_renderer as ui


def build_demo():
    import gradio as gr

    showcase = service.engine.run_builtin_showcase()["html"]
    with gr.Blocks(title="SpecCone · Lean 4 source audit", analytics_enabled=False) as demo:
        gr.HTML(ui.top(), js_on_load=ui.JS, apply_default_css=False)
        with gr.Tabs(elem_id="sc-tabs"):
            for index, label in enumerate(ui.TABS):
                with gr.Tab(label, render_children=True):
                    gr.HTML(
                        ui.banner() + ui.panel(index, showcase),
                        js_on_load=None,
                        apply_default_css=False,
                    )
    return demo


def create_app():
    import gradio as gr
    from fastapi import FastAPI
    from fastapi.responses import Response

    api = FastAPI(docs_url=None, redoc_url=None, openapi_url=None)
    admission = asyncio.Lock()

    def reply(status, payload):
        return Response(
            payload, status_code=status, media_type="application/json", headers=service.HEADERS
        )

    @api.middleware("http")
    async def route(request, call_next):
        path = request.url.path
        try:
            if request.method in {"HEAD", "GET"}:
                if path in {"/healthz", "/api/showcase"}:
                    return reply(200, service.public_get(path))
                # No Gradio upload/file/proxy/prediction endpoints. HTML panels use
                # our own same-origin POSTs, so inputs never enter component state.
                if path in {
                    "/",
                    "/config",
                    "/theme.css",
                    "/favicon.ico",
                    "/manifest.json",
                    "/robots.txt",
                    "/gradio_api/info",
                } or path.startswith(("/assets/", "/static/")):
                    return await call_next(request)
                raise service.WebError("Not found.", 404)
            if request.method != "POST":
                raise service.WebError("Unsupported method.", 405)
            if any(
                len(request.headers.getlist(k)) > 1
                for k in ("host", "origin", "content-length", "content-type", "sec-fetch-site")
            ):
                raise service.WebError("Duplicate header.")
            length = service.validate_request(path, request.headers)
            if admission.locked():
                raise service.WebError("Another audit is running. Try again shortly.", 429)
            end = time.monotonic() + service.safe.TIMEOUT

            async def read_input():
                body = bytearray()
                async for chunk in request.stream():
                    if len(chunk) + len(body) > length:
                        raise service.WebError("Upload exceeds its declared length.", 413)
                    body.extend(chunk)
                if len(body) != length:
                    raise service.WebError("Incomplete request.")
                return bytes(body)

            # Reserve the slot before buffering, including for slow uploaders.
            async with admission:
                body = await asyncio.wait_for(read_input(), timeout=service.safe.remaining(end))
                return reply(*await service.runner.run(path, body, end))
        except service.WebError as exc:
            return reply(*service.error(exc))
        except asyncio.TimeoutError:
            return reply(*service.error(service.WebError("Upload timed out.", 408)))

    return gr.mount_gradio_app(
        api,
        build_demo(),
        path="/",
        css=ui.CSS,
        ssr_mode=False,
        footer_links=[],
        allowed_paths=[],
        max_file_size=1,
        enable_monitoring=False,
        show_error=False,
        run_history=False,
        pwa=False,
        mcp_server=False,
    )


def main():
    port = int(os.getenv("PORT", "7860"))
    if not os.getenv("SPACE_ID") and importlib.util.find_spec("gradio") is None:
        if __package__:
            from .local_server import serve
        else:
            from local_server import serve
        return serve(port)

    import uvicorn

    host = "0.0.0.0" if os.getenv("SPACE_ID") else "127.0.0.1"
    uvicorn.run(
        create_app(),
        host=host,
        port=port,
        workers=1,
        loop="asyncio",
        access_log=False,
        proxy_headers=False,
    )


if __name__ == "__main__":
    main()
