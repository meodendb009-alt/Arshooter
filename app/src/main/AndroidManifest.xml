package com.example.arshooter

import android.Manifest
import android.app.Activity
import android.content.pm.PackageManager
import android.graphics.Canvas
import android.graphics.Color
import android.graphics.Paint
import android.opengl.GLES11Ext
import android.opengl.GLES20
import android.opengl.GLSurfaceView
import android.opengl.Matrix
import android.os.Bundle
import android.view.*
import android.widget.*
import com.google.ar.core.*
import java.nio.ByteBuffer
import java.nio.ByteOrder
import java.nio.FloatBuffer
import javax.microedition.khronos.egl.EGLConfig
import javax.microedition.khronos.opengles.GL10
import kotlin.math.*
import kotlin.random.Random

class Enemy(var x: Float, var y: Float, var z: Float) {
    var sx = 0f; var sy = 0f; var sr = -1f; var d = 0f
}
class Dot(val x: Float, val y: Float, val r: Float)

class MainActivity : Activity(), GLSurfaceView.Renderer {
    private var session: Session? = null
    private var installRequested = false
    private lateinit var glView: GLSurfaceView
    private var tex = 0
    private var prog = 0
    private var texSet = false
    private var vw = 1
    private var vh = 1
    private var viewportChanged = false
    private val enemies = mutableListOf<Enemy>()
    @Volatile private var hp = 100
    @Volatile private var score = 0
    @Volatile private var dots: List<Dot> = emptyList()
    private var last = System.nanoTime()
    private var spawnT = 0f
    private var blocked = false

    private fun fb(a: FloatArray): FloatBuffer =
        ByteBuffer.allocateDirect(a.size * 4).order(ByteOrder.nativeOrder())
            .asFloatBuffer().apply { put(a); position(0) }

    private val quad = fb(floatArrayOf(-1f, -1f, -1f, 1f, 1f, -1f, 1f, 1f))
    private val uvIn = fb(floatArrayOf(0f, 1f, 0f, 0f, 1f, 1f, 1f, 0f))
    private val uvOut = fb(FloatArray(8))

    override fun onCreate(b: Bundle?) {
        super.onCreate(b)
        window.addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON)
        val prefs = getSharedPreferences("crash", MODE_PRIVATE)
        val oldLog = prefs.getString("log", null)
        Thread.setDefaultUncaughtExceptionHandler { _, e ->
            prefs.edit().putString("log", android.util.Log.getStackTraceString(e).take(1200)).commit()
            android.os.Process.killProcess(android.os.Process.myPid())
        }
        glView = GLSurfaceView(this).apply {
            setEGLContextClientVersion(2)
            preserveEGLContextOnPause = true
            setRenderer(this@MainActivity)
            renderMode = GLSurfaceView.RENDERMODE_CONTINUOUSLY
        }
        val root = FrameLayout(this)
        root.addView(glView)
        root.addView(Overlay())
        val fire = Button(this).apply {
            text = "BẮN"; textSize = 20f
            setTextColor(Color.WHITE); setBackgroundColor(Color.RED)
            setOnClickListener { fire() }
        }
        root.addView(fire, FrameLayout.LayoutParams(300, 300, Gravity.BOTTOM or Gravity.END)
            .apply { setMargins(0, 0, 60, 80) })
        setContentView(root)
        if (oldLog != null) {
            prefs.edit().remove("log").apply()
            blocked = true
            showError("App bi crash lan truoc:\n" + oldLog)
        }
    }

    private fun showError(msg: String) {
        runOnUiThread {
            android.app.AlertDialog.Builder(this)
                .setTitle("Lỗi")
                .setMessage(msg)
                .setCancelable(false)
                .setPositiveButton("Đóng") { _, _ -> finish() }
                .show()
        }
    }

    override fun onResume() {
        super.onResume()
        if (blocked) return
        try {
            if (checkSelfPermission(Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
                requestPermissions(arrayOf(Manifest.permission.CAMERA), 1); return
            }
            if (session == null) {
                val av = ArCoreApk.getInstance().checkAvailability(this)
                if (av == ArCoreApk.Availability.UNSUPPORTED_DEVICE_NOT_CAPABLE) {
                    showError("Máy này không hỗ trợ ARCore nên không chạy được game AR.")
                    return
                }
                val st = ArCoreApk.getInstance().requestInstall(this, !installRequested)
                if (st == ArCoreApk.InstallStatus.INSTALL_REQUESTED) {
                    installRequested = true; return
                }
                session = Session(this).also { it.configure(Config(it)) }
            }
            session?.resume()
            glView.onResume()
        } catch (e: Throwable) {
            showError("Chi tiet loi: " + e.toString())
        }
    }

    override fun onPause() {
        super.onPause()
        glView.onPause()
        session?.pause()
    }

    override fun onRequestPermissionsResult(c: Int, p: Array<out String>, r: IntArray) {
        if (r.isEmpty() || r[0] != PackageManager.PERMISSION_GRANTED) {
            showError("Cần cấp quyền Camera cho app. Vào Cài đặt > Ứng dụng > AR Shooter > Quyền để bật.")
        }
    }

    // ---------- OpenGL: nền camera ----------
    private fun shader(type: Int, src: String): Int {
        val s = GLES20.glCreateShader(type)
        GLES20.glShaderSource(s, src); GLES20.glCompileShader(s); return s
    }

    override fun onSurfaceCreated(g: GL10?, c: EGLConfig?) {
        val t = IntArray(1)
        GLES20.glGenTextures(1, t, 0); tex = t[0]
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, tex)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MIN_FILTER, GLES20.GL_LINEAR)
        GLES20.glTexParameteri(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, GLES20.GL_TEXTURE_MAG_FILTER, GLES20.GL_LINEAR)
        val vs = shader(GLES20.GL_VERTEX_SHADER,
            "attribute vec4 aPos;attribute vec2 aTex;varying vec2 vTex;" +
            "void main(){gl_Position=aPos;vTex=aTex;}")
        val fs = shader(GLES20.GL_FRAGMENT_SHADER,
            "#extension GL_OES_EGL_image_external : require\n" +
            "precision mediump float;varying vec2 vTex;uniform samplerExternalOES uTex;" +
            "void main(){gl_FragColor=texture2D(uTex,vTex);}")
        prog = GLES20.glCreateProgram()
        GLES20.glAttachShader(prog, vs); GLES20.glAttachShader(prog, fs)
        GLES20.glLinkProgram(prog)
        texSet = false
    }

    override fun onSurfaceChanged(g: GL10?, w: Int, h: Int) {
        GLES20.glViewport(0, 0, w, h)
        vw = w; vh = h; viewportChanged = true
    }

    override fun onDrawFrame(g: GL10?) {
        GLES20.glClear(GLES20.GL_COLOR_BUFFER_BIT or GLES20.GL_DEPTH_BUFFER_BIT)
        val s = session ?: return
        if (!texSet) { s.setCameraTextureName(tex); texSet = true }
        if (viewportChanged) {
            @Suppress("DEPRECATION")
            s.setDisplayGeometry(windowManager.defaultDisplay.rotation, vw, vh)
            viewportChanged = false
        }
        val frame: Frame
        try { frame = s.update() } catch (e: Exception) { return }

        if (frame.hasDisplayGeometryChanged()) frame.transformDisplayUvCoords(uvIn, uvOut)
        GLES20.glDisable(GLES20.GL_DEPTH_TEST)
        GLES20.glUseProgram(prog)
        GLES20.glActiveTexture(GLES20.GL_TEXTURE0)
        GLES20.glBindTexture(GLES11Ext.GL_TEXTURE_EXTERNAL_OES, tex)
        val ap = GLES20.glGetAttribLocation(prog, "aPos")
        val at = GLES20.glGetAttribLocation(prog, "aTex")
        GLES20.glEnableVertexAttribArray(ap); GLES20.glEnableVertexAttribArray(at)
        GLES20.glVertexAttribPointer(ap, 2, GLES20.GL_FLOAT, false, 0, quad)
        GLES20.glVertexAttribPointer(at, 2, GLES20.GL_FLOAT, false, 0, uvOut)
        GLES20.glDrawArrays(GLES20.GL_TRIANGLE_STRIP, 0, 4)

        // ---------- Logic game ----------
        val now = System.nanoTime()
        val dt = (now - last) / 1e9f
        last = now
        val cam = frame.camera
        if (cam.trackingState != TrackingState.TRACKING) return

        val v = FloatArray(16); val p = FloatArray(16); val vp = FloatArray(16)
        cam.getViewMatrix(v, 0)
        cam.getProjectionMatrix(p, 0, 0.1f, 100f)
        Matrix.multiplyMM(vp, 0, p, 0, v, 0)

        if (hp > 0) {
            spawnT += dt
            if (spawnT > 1.5f && enemies.size < 8) {
                spawnT = 0f
                val a = Random.nextFloat() * 2f * PI.toFloat()
                val d = 3f + Random.nextFloat() * 2f
                val w = cam.pose.transformPoint(
                    floatArrayOf(d * sin(a), Random.nextFloat() * 0.8f - 0.4f, -d * cos(a)))
                enemies.add(Enemy(w[0], w[1], w[2]))
            }
            val iter = enemies.iterator()
            while (iter.hasNext()) {
                val e = iter.next()
                val dx = cam.pose.tx() - e.x
                val dy = cam.pose.ty() - e.y
                val dz = cam.pose.tz() - e.z
                val dist = sqrt(dx * dx + dy * dy + dz * dz)
                if (dist < 0.4f) { hp -= 10; iter.remove(); continue }
                val k = 0.35f * dt / dist
                e.x += dx * k; e.y += dy * k; e.z += dz * k
                e.d = dist
                val q = FloatArray(4)
                Matrix.multiplyMV(q, 0, vp, 0, floatArrayOf(e.x, e.y, e.z, 1f), 0)
                if (q[3] > 0f) {
                    e.sx = (q[0] / q[3] + 1f) / 2f * vw
                    e.sy = (1f - q[1] / q[3]) / 2f * vh
                    e.sr = vw * 0.1f / max(dist, 0.3f) * 3f
                } else e.sr = -1f
            }
        }
        dots = enemies.filter { it.sr > 0 }.map { Dot(it.sx, it.sy, it.sr) }
    }

    private fun fire() {
        glView.queueEvent {
            if (hp <= 0) return@queueEvent
            val cx = vw / 2f; val cy = vh / 2f
            val hit = enemies
                .filter { it.sr > 0 && hypot(it.sx - cx, it.sy - cy) < it.sr }
                .minByOrNull { it.d }
            if (hit != null) { enemies.remove(hit); score++ }
        }
    }

    // ---------- Lớp vẽ: địch, tâm ngắm, thanh máu ----------
    inner class Overlay : View(this@MainActivity) {
        private val p = Paint(Paint.ANTI_ALIAS_FLAG)

        override fun onTouchEvent(e: MotionEvent): Boolean {
            if (hp <= 0 && e.action == MotionEvent.ACTION_DOWN) {
                glView.queueEvent { enemies.clear(); hp = 100; score = 0 }
            }
            return true
        }

        override fun onDraw(c: Canvas) {
            p.style = Paint.Style.FILL
            p.color = Color.argb(200, 220, 50, 50)
            for (d in dots) c.drawCircle(d.x, d.y, d.r, p)

            val cx = width / 2f; val cy = height / 2f
            p.color = Color.GREEN; p.style = Paint.Style.STROKE; p.strokeWidth = 4f
            c.drawCircle(cx, cy, 40f, p)
            c.drawLine(cx - 60, cy, cx + 60, cy, p)
            c.drawLine(cx, cy - 60, cx, cy + 60, p)

            val h = hp.coerceAtLeast(0)
            p.style = Paint.Style.FILL
            p.color = Color.DKGRAY; c.drawRect(40f, 80f, 440f, 120f, p)
            p.color = if (h > 30) Color.GREEN else Color.RED
            c.drawRect(40f, 80f, 40f + 4f * h, 120f, p)
            p.color = Color.WHITE; p.textSize = 44f
            c.drawText("Máu: $h%", 40f, 170f, p)
            c.drawText("Điểm: $score", 40f, 220f, p)

            if (hp <= 0) {
                p.textSize = 80f; p.textAlign = Paint.Align.CENTER
                c.drawText("GAME OVER", width / 2f, height / 2f, p)
                p.textSize = 40f
                c.drawText("Chạm để chơi lại", width / 2f, height / 2f + 70, p)
                p.textAlign = Paint.Align.LEFT
            }
            postInvalidateOnAnimation()
        }
    }
}
